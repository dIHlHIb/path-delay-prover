import Std
namespace Delay

def S : Int := 1000000000000
def half : Int := S / 2
structure Curve where
  a : Int
  b : Int
  c : Int
  deriving BEq, Inhabited, Repr
structure Box where
  lo : Curve
  hi : Curve
  deriving BEq, Inhabited, Repr
abbrev Slab := Array Box
abbrev Ends := Array (Int × Int)
abbrev Edge := Int × Int
abbrev Margins := Nat → Slab → Option (List Edge)
def Curve.eval (f : Curve) (a b : Int) : Int :=
  a*a*f.a + 2*a*b*f.b + b*b*f.c
def Box.side (x : Box) (s : Int) := if s > 0 then x.hi else x.lo
def Box.ordered (v : Box) : Bool :=
  v.lo.a ≤ v.hi.a && v.lo.b ≤ v.hi.b && v.lo.c ≤ v.hi.c
def starts (b : Slab) : Ends := b.map fun x => (x.lo.a,x.hi.a)
def ends (b : Slab) : Ends := b.map fun x => (x.lo.c,x.hi.c)
def gap (f : Curve) (scale : Int) (bound : Edge) : Edge :=
  (scale*(f.b-f.a)-bound.1, scale*(f.c-f.b)-bound.2)
def strict (e : Edge) : Bool := e.1 > 0 && e.2 > 0

-- floor/ceil of scaled observations at rational positions b/(a+b),
-- including a factor (a+b)^2. Continuity extends these comparisons.
structure Trace where
  floor : Nat → Nat → Int → Int → Int
  ceil : Nat → Nat → Int → Int → Int
  hitLo : Int
  hitHi : Int

def AtKnot (x : Trace) (k : Nat) (v : Ends) : Prop :=
  ∀ i (h : i < v.size), v[i].1 ≤ x.floor k i 1 0 ∧ x.ceil k i 1 0 ≤ v[i].2

def Tube (x : Trace) (k : Nat) (v : Slab) : Prop :=
  ∀ i (h : i < v.size) (a b : Int), 0 ≤ a → 0 ≤ b → 0 < a+b →
    v[i].lo.eval a b ≤ x.floor k i a b ∧ x.ceil k i a b ≤ v[i].hi.eval a b

def Joined (x : Trace) : Prop :=
  ∀ k i, x.floor k i 0 1 = x.floor (k+1) i 1 0 ∧ x.ceil k i 0 1 = x.ceil (k+1) i 1 0

-- First contact and current/chord estimates are external. An escape
-- forces a nonpositive affine combination of the two endpoint margins
-- for one face. A nonpositive endpoint alone also gives such weights.
def ODEstep (margins : Margins) (x : Trace) : Prop :=
  ∀ k b es, AtKnot x k (starts b) → b.all Box.ordered = true →
    margins k b = some es → ¬ Tube x k b →
    ∃ e ∈ es, ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ a*e.1 + b*e.2 ≤ 0

theorem inward {e : Edge} (ok : strict e = true) {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) : 0 < a*e.1 + b*e.2 := by
  simp only [strict, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h1 := Int.mul_nonneg ha (Int.le_of_lt ok.1)
  have h2 := Int.mul_nonneg hb (Int.le_of_lt ok.2)
  by_cases h' : a > 0
  · have := Int.mul_pos h' ok.1
    omega
  · have := Int.mul_pos (show 0 < b by omega) ok.2
    omega
#print axioms inward

def step (margins : Margins) (k : Nat) (prev : Ends) (b : Slab) : Bool :=
  prev == starts b && b.all Box.ordered &&
    match margins k b with
    | none => false
    | some es => es.length == 2*b.size && es.all strict

theorem step_sound {margins : Margins} {x : Trace} (ode : ODEstep margins x)
    (joins : Joined x) {k : Nat} {prev : Ends} {b : Slab} (init : AtKnot x k prev)
    (ok : step margins k prev b = true) : Tube x k b ∧ AtKnot x (k+1) (ends b) := by
  simp only [step, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨heq,hord⟩,ok⟩ := ok
  subst prev
  have t : Tube x k b := by
    apply Classical.byContradiction
    intro fail
    split at ok
    · contradiction
    · rename_i es hs
      obtain ⟨e,mem,a,c,ha,hc,h,le⟩ := ode k b es init hord hs fail
      have all := (Bool.and_eq_true _ _).mp ok
      exact (Int.not_le_of_gt (inward (List.all_eq_true.mp all.2 e mem) ha hc h)) le
  refine ⟨t, ?_⟩
  intro i hi
  simp only [ends, Array.size_map] at hi
  have ht := t i hi 0 1 (by decide) (by decide) (by decide)
  rw [(joins k i).1, (joins k i).2] at ht
  simpa [ends,Curve.eval] using ht
#print axioms step_sound

-- q is the endpoint of a subinterval of [0,r]. These are precisely
-- the three Bernstein controls for the restriction, with denominators cleared.
def below (f : Curve) (r q : Int) : Bool :=
  f.a < half && (r-q)*f.a + q*f.b < r*half && f.eval (r-q) q < r*r*half
def above (f : Curve) (r q : Int) : Bool := r*r*half < f.eval (r-q) q

structure Window where
  out : Nat
  parts : Int
  early : Int
  late : Int
  deriving Repr

def time (w : Window) (k : Nat) : Int := k*w.parts
def event (w : Window) (k : Nat) (b : Slab) : Bool :=
  let t := time w k
  let t' := t+w.parts
  let v := b[w.out]!
  (w.out < b.size) &&
    (w.early ≤ t || below v.hi w.parts (min w.early t' - t)) &&
    (w.late ≤ t || t' < w.late || above v.lo w.parts (w.late-t))

-- Analytic first-passage facts. hitLo and hitHi round the first touch
-- down/up in units 1/(m*parts). No monotonicity after first touch.
structure Passage (x : Trace) (out : Nat) (r : Int) : Prop where
  initial : 0 ≤ x.hitLo
  exclude : ∀ k b, out < Array.size b → Tube x k b →
    (k : Int)*r ≤ x.hitLo → ∀ q, 0 ≤ q → q ≤ r →
    below b[out]!.hi r q = true → (k : Int)*r + q ≤ x.hitLo
  cross : ∀ k b, out < Array.size b → Tube x k b →
    ∀ q, 0 ≤ q → q ≤ r → above b[out]!.lo r q = true → x.hitHi ≤ (k : Int)*r + q

def Progress (x : Trace) (w : Window) (k : Nat) : Prop :=
  min w.early (time w k) ≤ x.hitLo ∧ (w.late ≤ time w k → x.hitHi ≤ w.late)

theorem advance {w : Window} {x : Trace} (hp : Passage x w.out w.parts)
    (hr : 0 < w.parts) {k : Nat} {b : Slab} (t : Tube x k b)
    (h : Progress x w k) (ev : event w k b = true) : Progress x w (k+1) := by
  simp only [event, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ev
  obtain ⟨⟨ho,early⟩,late⟩ := ev
  unfold Progress at *
  rw [show time w (k+1) = time w k + w.parts by simp [time, Int.add_mul]]
  unfold time at *
  constructor
  · by_cases a : w.early ≤ (k : Int)*w.parts
    · omega
    · have q := hp.exclude k b ho t (by omega)
        (min w.early (k*w.parts+w.parts) - k*w.parts) (by omega) (by omega)
        (early.resolve_left a)
      omega
  · intro hl
    by_cases a : w.late ≤ (k : Int)*w.parts
    · exact h.2 a
    · have q := hp.cross k b ho t (w.late - k*w.parts) (by omega) (by omega)
        (late.resolve_left (by omega))
      omega
#print axioms advance

def replay (margins : Margins) (w : Window) : List Slab → Nat → Ends → Bool
  | [], k, _ => w.late ≤ time w k
  | b::bs, k, prev =>
    if step margins k prev b && event w k b then replay margins w bs (k+1) (ends b)
    else false

def accepts (margins : Margins) (w : Window) (init : Ends) (rows : List Slab) : Bool :=
  0 < w.parts && 0 < w.late && w.early < w.late && replay margins w rows 0 init

theorem certificate {x : Trace} {w : Window} {margins : Margins} {init : Ends} {rows : List Slab}
    (ode : ODEstep margins x) (joins : Joined x) (passage : Passage x w.out w.parts)
    (start : AtKnot x 0 init) (ok : accepts margins w init rows = true) :
    w.early ≤ x.hitLo ∧ x.hitHi ≤ w.late := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hr,hl⟩,hed⟩,ok⟩ := ok
  have inv : Progress x w 0 := by
    have := passage.initial
    simp [Progress,time] <;> omega
  generalize 0 = k at start inv ok
  induction rows generalizing k init with
  | nil =>
    simp only [replay, decide_eq_true_eq] at ok
    unfold Progress at inv
    omega
  | cons b bs ih =>
    rw [replay] at ok
    split at ok
    · rename_i both
      obtain ⟨s,e⟩ := (Bool.and_eq_true _ _).mp both
      obtain ⟨t,j⟩ := step_sound ode joins start s
      exact ih (k+1) j (advance passage hr t inv e) ok
    · contradiction
#print axioms certificate

def flat (x : Int) : Curve := ⟨x,x,x⟩
def fixed (p : Curve) : Box := ⟨p,p⟩
def Curve.zip (f g : Curve) (op : Int → Int → Int) : Curve :=
  ⟨op f.a g.a, op f.b g.b, op f.c g.c⟩
def Curve.map (f : Curve) (op : Int → Int) : Curve := ⟨op f.a,op f.b,op f.c⟩
def Curve.high (f : Curve) := max (max f.a f.b) f.c
def Curve.low (f : Curve) := min (min f.a f.b) f.c
def Curve.bend (f : Curve) := f.a+f.c-2*f.b
def Curve.span (f : Curve) := f.c-f.a
def absI (x : Int) : Int := x.natAbs
def sq (x : Int) := x*x
def hinge (x : Int) := sq (max 0 x)
def up (n d : Int) := -((-n) / d)
def ramp (m : Int) (k : Nat) : Box :=
  let value := fun (j : Int) => min S ((2*k+j)*(S/(20*m)))
  fixed ⟨value 0,value 1,value 2⟩

-- Transfer four controls per observation, in wire order, explicitly
-- reusing the previous endpoints for the left controls.
def makeSlab (prev : Ends) (v : Array Int) : Slab :=
  (Array.range prev.size).map fun i =>
    ⟨⟨prev[i]!.1,v[4*i]!,v[4*i+1]!⟩,⟨prev[i]!.2,v[4*i+2]!,v[4*i+3]!⟩⟩

def readRows (init : Ends) (s : String) (diff : Bool) : Option (List Slab) := do
  let mut prev := init
  let mut sums := Array.replicate 5 (Array.replicate (4*init.size) (0:Int))
  let mut rows := #[]
  for line in s.trim.splitOn "\n" do
    let mut v := #[]
    for word in line.splitOn " " do
      v := v.push (← word.toInt?)
    guard (v.size == 4*init.size)
    if diff then
      for j in [:5] do
        let old := sums[j]!
        for i in [:v.size] do
          v := v.set! i (v[i]! + old[i]!)
        sums := sums.set! j v
    let b := makeSlab prev v
    prev := ends b
    rows := rows.push b
  return rows.toList

-- Acceptance requires a successful decode, with no assumption about
-- the producer of the data.
def validate (margins : Margins) (w : Window) (init : Ends)
    (text : String) (diff : Bool) : Bool :=
  match readRows init text diff with
  | none => false
  | some bs => accepts margins w init bs

theorem valid_sound {x : Trace} {w : Window} {margins : Margins} {init : Ends}
    {text : String} {diff : Bool} (ode : ODEstep margins x) (joins : Joined x)
    (passage : Passage x w.out w.parts) (start : AtKnot x 0 init)
    (ok : validate margins w init text diff = true) :
    w.early ≤ x.hitLo ∧ x.hitHi ≤ w.late := by
  unfold validate at ok
  split at ok
  · contradiction
  · exact certificate ode joins passage start ok
#print axioms valid_sound
namespace Path

-- Path.h units: fs, aF, mV. Stages are numbered from one.
inductive Kind | inv | nand2 | nor2 deriving BEq, Inhabited
structure Gate where
  kind : Kind
  load : Edge
  link : Int
  th : Array Edge
  deriving Inhabited
structure Net where
  duration : Edge
  stages : Array Gate
  m : Int
  pair : Bool

def Net.n (p : Net) := p.stages.size
def Net.g (p : Net) (i : Nat) : Gate := p.stages[i-1]!
def Net.stack (p : Net) (i : Nat) : Int :=
  let kind := (p.g i).kind
  if kind == .inv then 0 else if (kind == .nand2) == (i%2 == 1) then 1 else -1
def milli := S/1000
def Net.link (p : Net) (i : Nat) : Int :=
  if i == 0 || i > p.n then 0 else (p.g i).link*milli
def Net.cap (p : Net) (i : Nat) : Edge :=
  let d := (p.g i).load
  (d.1*milli,d.2*milli)

def inRange (d : Edge) (l h : Int) : Bool := l ≤ d.1 && d.1 ≤ d.2 && d.2 ≤ h
def Net.valid (p : Net) : Bool :=
  inRange p.duration 1000 30000 && 1 ≤ p.n && p.n ≤ 32 &&
  [5,10,16,20,25,32,40,50,64,80,100,125,160,200,250,400,500].contains p.m &&
  S % (20*p.m) == 0 && (List.range p.n).all fun j =>
    let i := j+1
    let g := p.g i
    inRange g.load 500 5000 && 0 ≤ g.link && g.link ≤ 1000 &&
    p.link i + p.link (i+1) < (p.cap i).1 &&
    g.th.size == (if g.kind == .inv then 2 else 4) && g.th.all (fun v => inRange v (-100) 100)

def Net.initial (p : Net) : Ends := Id.run do
  let mut vs := #[]
  for i in [1:p.n+1] do
    vs := vs.push (0,0)
    if p.pair then vs := vs.push (0,0)
    if p.stack i != 0 then
      let a := if p.stack i == 1 then S else 0
      vs := vs.push (a,a)
      if p.pair && p.stack i == 1 then vs := vs.push (0,0)
  return vs

def Net.out (p : Net) : Nat :=
  p.initial.size - (1 + p.pair.toNat + (p.stack p.n != 0).toNat +
    (p.pair && p.stack p.n == 1).toNat)

def dot (a b : Int) := up (a*b) S
def times (d : Edge) (v : Int) := dot v (if v<0 then d.1 else d.2)
def solve (d : Edge) (v : Int) := up (v*S) (if v>0 then d.1 else d.2)
def mapE (f : Int → Int) (v : Edge) : Edge := (f v.1,f v.2)
def plus (a b : Edge) (c : Int := S) : Edge := (a.1+dot c b.1,a.2+dot c b.2)
def ground := fixed (flat 0)
def supply := fixed (flat S)

-- Signed current in src/check.cpp. p and q are the signed drain and
-- source choices. Reverse flow can change the extremizing threshold.
structure Device where
  pol : Int
  weight : Int
  low : Int
  high : Int
  p : Curve
  q : Curve

def device (s pol k : Int) (th : Edge) (out src : Box) : Device :=
  ⟨pol,s*pol*k,(350+th.1)*milli,(350+th.2)*milli,out.side (-s),src.side s⟩

def Device.pad (a : Device) (u : Box) : Int :=
  let term := fun (j : Int) (v : Curve) =>
    let line := fun (b : Curve) => b.zip v (fun x y => a.pol*(x+y-S)-a.low)
    let l := line u.lo
    let h := line u.hi
    let peak := max 0 (max l.high h.high)
    let span := max (absI l.span) (absI h.span)
    let bend := max (absI l.bend) (absI h.bend)
    2*peak*bend + if j*a.weight < 0 then min (sq span) (4*sq peak) else 0
  absI a.weight * (term (-1) a.p + term 1 a.q)

def endOf (f : Curve) (right : Bool) := if right then f.c else f.a
def Device.diff (a : Device) (r : Bool) := endOf a.q r - endOf a.p r

def Device.value (a : Device) (r : Bool) (l h : Int) : Int :=
  let take := decide (a.weight * a.diff r ≥ 0)
  let g := if take then h else l
  let th := if take == (a.pol>0) then a.low else a.high
  let f := fun v => hinge (a.pol*(g+endOf v r-S)-th)
  a.weight * (f a.q - f a.p)

def current (u : Box) (a : Device) (other : Option Device := none) : Edge :=
  let err := a.pad u + match other with | none => 0 | some b => b.pad u
  let bound := fun (r : Bool) =>
    let l := endOf u.lo r
    let h := endOf u.hi r
    let best := match other with
      | none => a.value r l h
      | some b =>
        let joint := fun x y => a.value r x y + b.value r x y
        if a.weight*a.diff r*(b.weight*b.diff r)<0 then
          let tile := fun (j : Int) =>
            joint (l+(h-l)*j/16) (l+up ((h-l)*(j+1)) 16)
          (List.range 15).foldl (fun m (j : Nat) => max m (tile (j+1))) (tile 0)
        else joint l h
    up (4*best+err) (400*S)
  (bound false,bound true)

def flux (p : Net) (i : Nat) (s : Int) (u v z : Box) (which : Nat := 0) : Edge :=
  let k : Int := if i%2 == 1 then 56 else 42
  let t := p.stack i
  let th := (p.g i).th
  let drive := device s 1 k th[0]! v (if t==1 then z else supply)
  let oppose := device s (-1) (98-k) th[1]! v (if t == -1 then z else ground)
  if t == 0 then current u drive (some oppose) else
    let on := if t==1 then supply else ground
    let rail := device s t (if t==1 then k else 98-k) th[2]! z on
    if which == 2 then
      let series := device (-s) t (if t==1 then k else 98-k) th[if t<0 then 1 else 0]! v z
      plus (current u series) (current on rail)
    else
      let off := device s (-t) (if t==1 then 98-k else k) th[3]! v (if t==1 then ground else supply)
      let result := current on off
      if which == 3 then plus result (plus (current on rail) (current u oppose))
      else plus result (current u drive (some oppose))

def reduce (a : Edge) (link : Int) (d : Edge) : Option Edge := do
  if link != 0 then guard (d.1 > 0 && d.2 ≥ d.1)
  let b := if link == 0 then a else
    (a.1-up (link*link) d.1,a.2+up (-link*link) d.2)
  guard (b.1 > 0 && b.2 ≥ b.1)
  return b

structure Pivots where
  left : Array Edge
  right : Array Edge
  diag : Array Edge

def pivots (p : Net) : Option Pivots := do
  guard p.valid
  let mut left := #[(0,0)]
  let mut right : Array Edge := Array.replicate (p.n+2) (0,0)
  let mut diag := right
  for i in [1:p.n+1] do
    let v ← if i==1 then some (p.cap i) else reduce (p.cap i) (p.link i) left[i-1]!
    left := left.push v
  for j in [:p.n] do
    let i := p.n-j
    let d := right[i+1]!
    right := right.set! i (← reduce (p.cap i) (p.link (i+1)) d)
    diag := diag.set! i (← reduce left[i]! (p.link (i+1)) d)
  return ⟨left,right,diag⟩

def narrow (x : Box) (s : Int) (limit : Curve) (force := false) : Box :=
  let v := limit.zip (x.side (-s)) (fun a b => max a (s*b))
  if force || v.a < s*(x.side s).a then
    let f := v.map (s*·)
    if s>0 then ⟨x.lo,f⟩ else ⟨f,x.hi⟩
  else x

def zip3 (a b c : Curve) (f : Int → Int → Int → Int) : Curve :=
  ⟨f a.a b.a c.a, f a.b b.b c.b, f a.c b.c c.c⟩

structure Bands where
  x : Box := ground
  y : Box := ground
  z : Box := ground
  w : Box := ground
  deriving Inhabited

def unpack (p : Net) (k : Nat) (b : Slab) : Array Bands := Id.run do
  let mut result : Array Bands := #[{x := ramp p.m k}]
  let mut j := 0
  for i in [1:p.n+1] do
    let x := b[j]!
    j := j+1
    let y := if p.pair then b[j]! else ground
    j := j+p.pair.toNat
    let z := if p.stack i != 0 then b[j]! else ground
    j := j+(p.stack i != 0).toNat
    let both := p.pair && p.stack i == 1
    let w := if both then b[j]! else ground
    j := j+both.toNat
    result := result.push ⟨x,y,z,w⟩
  return result.push {}

def tighten (p : Net) (b : Array Bands) (i : Nat) : Box :=
  let f := b[i]!
  if !p.pair || i==0 then f.x else
    [(-1:Int),1].foldl (fun v s =>
      let limit := zip3 (f.y.side s) (b[i-1]!.x.side (-s)) (b[i+1]!.x.side (-s)) fun y l h =>
        s*y+solve (p.cap i) (dot (-s*p.link i) l + dot (-s*p.link (i+1)) h)
      narrow v s limit) f.x

abbrev Both := Edge × Edge
def pick (b : Both) (s : Int) := if s>0 then b.2 else b.1
def signs (f : Int → Edge) : Both := (f (-1),f 1)

-- Compute both signed elimination messages. Then recompute the
-- adjacent contribution after restricting to the actual face.
def inspect (p : Net) (d : Pivots) (k : Nat) (raw : Slab) : Option (List Edge) := do
  guard (raw.size == p.initial.size && k < 1500*p.m)
  guard (raw.all fun f => -2*S < f.lo.low && f.hi.high < 2*S)
  let b := unpack p k raw
  let box := (Array.range (p.n+1)).map (tighten p b)
  let rising := decide ((k:Int) < 10*p.m)
  let speed := if rising then mapE (· * (S/10000)) p.duration else (S,S)
  let speedOf := mapE (times speed)
  let input := if rising then S/10 else 0
  let mut pre : Array Both := #[((-input,-input),(input,input))]
  let mut post : Array Both := Array.replicate (p.n+2) ((0,0),(0,0))
  let mut es : List Edge := []
  for i in [1:p.n+1] do
    let u := box[i-1]!
    let v := box[i]!
    let z := b[i]!.z
    let currents := signs fun s => speedOf (flux p i s u v z)
    post := post.set! i currents
    let prior := pre[i-1]!
    pre := pre.push (signs fun s =>
      mapE (solve d.left[i]!) (plus (pick currents s) (pick prior (-s)) (p.link i)))
    if p.stack i != 0 then
      for s in [(-1:Int),1] do
        let e := speedOf (flux p i s u v (fixed (z.side s)) 2)
        es := gap (z.side s) (2*p.m*s) (mapE (4*·) e) :: es
  for j in [:p.n] do
    let i := p.n-j
    let a := post[i]!
    let h := post[i+1]!
    post := post.set! i (signs fun s =>
      mapE (solve d.right[i]!) (plus (pick a s) (pick h (-s)) (p.link (i+1))))
  for i in [1:p.n+1] do
    let stage := b[i]!
    let prev := box[i-1]!
    let next := b[i+1]!.x
    let c := p.link i
    let e := p.link (i+1)
    let cap := p.cap i
    for s in [(-1:Int),1] do
      let f := stage.x.side s
      let v := fixed f
      let mut u := prev
      let mut l := pick pre[i-1]! (-s)
      let mut h := pick post[i+1]! (-s)
      if p.pair && i>1 && c≥15*milli then
        let bd := zip3 (stage.y.side s) f (next.side (-s)) (fun y x n =>
          up ((times cap (s*(y-x)) + dot (-s*e) n)*S) c)
        let bd := bd.zip (u.side (-s)) (fun a z => max (s*z) a)
        if bd.high < 145*(S/100) then u := narrow u s bd
        if u != prev then
          let a := speedOf (flux p (i-1) (-s) b[i-2]!.x u b[i-1]!.z)
          l := mapE (solve d.left[i-1]!) (plus a (pick pre[i-2]! s) (p.link (i-1)))
      if e != 0 then
        let a := speedOf (flux p (i+1) (-s) v next b[i+1]!.z)
        h := mapE (solve d.right[i+1]!) (plus a (pick post[i+2]! s) (p.link (i+2)))
      let a := speedOf (flux p i s u v stage.z)
      let total := plus (plus a l c) h e
      es := gap f (2*p.m*s) (mapE (solve d.diag[i]!) total) :: es
      if p.pair then
        let y := stage.y.side s
        let w := stage.w.side s
        let adj := (prev.side s).zip (next.side s) (fun x z => dot (s*c) x + dot (s*e) z)
        let bx := adj.zip y (fun t r => solve cap t - s*r)
        let bz := w.zip y (fun r q => s*S+4*times cap (s*(r-q)))
        let zz := if p.stack i == 1 then narrow stage.z s bz else stage.z
        let yy := narrow box[i]! (-s) bx true
        let q := speedOf (flux p i s prev yy zz)
        es := gap y (2*p.m*s) (mapE (solve cap) q) :: es
        if p.stack i == 1 then
          let bt := y.zip w (fun r q => -s*S+4*times cap (s*(r-q)))
          let bw := zip3 adj (stage.z.side s) w (fun t z r =>
            solve cap (t+up (s*(z-S)) 4) - s*r)
          let vz := narrow stage.z (-s) bt
          let vx := narrow box[i]! (-s) bw
          let combined := speedOf (flux p i s prev vx vz 3)
          es := gap w (2*p.m*s) (mapE (solve cap) combined) :: es
  return es

def slab (p : Net) : Margins :=
  match pivots p with
  | none => fun _ _ => none
  | some d => inspect p d

def parts : Int := 100000
def window (p : Net) (a b : Int) : Window := ⟨p.out,parts,a,b⟩
def check (p : Net) (a b : Int) (text : String) : Bool :=
  p.valid && validate (slab p) (window p a b) p.initial text false

def Models (p : Net) (x : Trace) : Prop :=
  ODEstep (slab p) x ∧ Joined x ∧ Passage x p.out parts ∧ AtKnot x 0 p.initial

theorem checked_ticks {p : Net} {x : Trace} {l h : Int} {data : String}
    (accept : check p l h data = true) (model : Models p x) :
    l ≤ x.hitLo ∧ x.hitHi ≤ h := by
  obtain ⟨ode,j,pa,z⟩ := model
  exact valid_sound ode j (w := window p l h) pa z ((Bool.and_eq_true _ _).mp accept).2
#print axioms checked_ticks

-- Clock conversion. u=m*parts, t/q normalized ticks, r/d femtoseconds.
-- Return a numerator with denominator 10000*u*q*d, in ps.
def clock (u t q r d : Int) : Int :=
  (min t (10*u*q) - 5*u*q)*r + (max 0 (t-10*u*q))*(10000*d)
def delay (u t r : Int) := clock u t 1 r 1
def lower (p : Net) (t : Int) :=
  min (delay (p.m*parts) t p.duration.1) (delay (p.m*parts) t p.duration.2)
def upper (p : Net) (t : Int) :=
  max (delay (p.m*parts) t p.duration.1) (delay (p.m*parts) t p.duration.2)

theorem clock_mono {u a b q r d : Int} (hle : a ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    clock u a q r d ≤ clock u b q r d := by
  unfold clock
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (by omega) hr)
    (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))

theorem ramp_between {u t q r d l h : Int} (lo : l*d ≤ r) (hi : r ≤ h*d) :
    min (clock u t q (l*d) d) (clock u t q (h*d) d) ≤ clock u t q r d ∧
    clock u t q r d ≤ max (clock u t q (l*d) d) (clock u t q (h*d) d) := by
  unfold clock
  let a := min t (10*u*q) - 5*u*q
  by_cases ha : 0 ≤ a
  · have h₁ := Int.mul_le_mul_of_nonneg_left lo ha
    have h₂ := Int.mul_le_mul_of_nonneg_left hi ha
    dsimp [a] at h₁ h₂
    omega
  · have h₁ := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) lo
    have h₂ := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) hi
    dsimp [a] at h₁ h₂
    omega

theorem scale_clock (u t q r d : Int) (hq : 0 ≤ q) :
    clock u (t*q) q (r*d) d = delay u t r * (q*d) := by
  have hmin : min (t*q) (10*u*q) = min t (10*u)*q := by
    by_cases a : t ≤ 10*u
    · rw [Int.min_eq_left (Int.mul_le_mul_of_nonneg_right a hq), Int.min_eq_left a]
    · have a' : 10*u ≤ t := by omega
      rw [Int.min_eq_right (Int.mul_le_mul_of_nonneg_right a' hq), Int.min_eq_right a']
  have hmax : max 0 (t*q-10*u*q) = max 0 (t-10*u)*q := by
    rw [← Int.sub_mul]
    by_cases a : 0 ≤ t-10*u
    · rw [Int.max_eq_right (Int.mul_nonneg a hq), Int.max_eq_right a]
    · have a' : t-10*u ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_right a' hq
      rw [Int.zero_mul] at this
      rw [Int.max_eq_left this, Int.max_eq_left a', Int.zero_mul]
  unfold delay clock
  rw [hmin,hmax,← Int.sub_mul]
  simp only [Int.mul_one, Int.add_mul]
  ac_rfl

def Physical (p : Net) (x : Trace) (l h : Int) : Prop :=
  ∀ t q r d : Int, 0 < q → 0 < d → x.hitLo*q ≤ t → t ≤ x.hitHi*q →
    p.duration.1*d ≤ r → r ≤ p.duration.2*d →
    l*(q*d) ≤ clock (p.m*parts) t q r d ∧ clock (p.m*parts) t q r d ≤ h*(q*d)

theorem checked_delay {p : Net} {x : Trace} {l h : Int} {data : String}
    (accept : check p l h data = true) (model : Models p x) :
    Physical p x (lower p l) (upper p h) := by
  have tick := checked_ticks accept model
  have val := (Bool.and_eq_true _ _).mp accept |>.1
  simp only [Net.valid, inRange, Bool.and_eq_true, decide_eq_true_eq] at val
  intro t q r d hq hd al ah lo hi
  have hr : 0 ≤ r := Int.le_trans (Int.mul_nonneg (by omega) (by omega)) lo
  have hl := ramp_between (u := p.m*parts) (t := l*q) (q := q) lo hi |>.1
  have hh := ramp_between (u := p.m*parts) (t := h*q) (q := q) lo hi |>.2
  simp only [scale_clock _ _ _ _ _ (Int.le_of_lt hq)] at hl hh
  have hmul := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hd)
  have left := clock_mono (u := p.m*parts) (q := q)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right tick.1 (Int.le_of_lt hq)) al) hr (Int.le_of_lt hd)
  have right := clock_mono (u := p.m*parts) (q := q)
    (Int.le_trans ah (Int.mul_le_mul_of_nonneg_right tick.2 (Int.le_of_lt hq))) hr (Int.le_of_lt hd)
  constructor
  · refine Int.le_trans ?_ (Int.le_trans hl left)
    unfold lower
    exact Int.le_min.mpr ⟨Int.mul_le_mul_of_nonneg_right (Int.min_le_left _ _) hmul,
      Int.mul_le_mul_of_nonneg_right (Int.min_le_right _ _) hmul⟩
  · refine Int.le_trans (Int.le_trans right hh) ?_
    unfold upper
    exact Int.max_le.mpr ⟨Int.mul_le_mul_of_nonneg_right (Int.le_max_left _ _) hmul,
      Int.mul_le_mul_of_nonneg_right (Int.le_max_right _ _) hmul⟩
#print axioms clock_mono
#print axioms ramp_between
#print axioms scale_clock
#print axioms checked_delay
end Path
end Delay
