import GateRows
namespace Delay.Path.Inspect

abbrev Messages := Array Both
abbrev State := MProd (List Edge) (MProd Messages Messages)

def boxes (p : Net) (b : Array Bands) := (Array.range (p.n+1)).map (tighten p b)
def zero : Both := ((0,0),(0,0))
def initial (p : Net) (k : Nat) : State :=
  let x := inputSlope p k
  ⟨[],⟨Array.replicate (p.n+2) zero,#[((-x,-x),(x,x))]⟩⟩

def drive (p : Net) (k : Nat) (b : Array Bands) (i : Nat) : Both :=
  let box := boxes p b
  signs fun s => mapE (times (factor p k)) (flux p i s box[i-1]! box[i]! b[i]!.z)

def node (p : Net) (k : Nat) (b : Array Bands) (i : Nat) (s : Int) : Edge :=
  let box := boxes p b
  let z := b[i]!.z
  let e := mapE (times (factor p k)) (flux p i s box[i-1]! box[i]! (fixed (z.side s)) 2)
  gap (z.side s) (2*p.m*s) (mapE (4*·) e)

def update (p : Net) (d : Pivots) (k : Nat) (b : Array Bands) (i : Nat) (a : State) : State :=
  let currents := drive p k b i
  let post := a.2.1.set! i currents
  let prior := a.2.2[i-1]!
  let pre := a.2.2.push (signs fun s =>
    mapE (solve d.left[i]!) (plus (pick currents s) (pick prior (-s)) (p.link i)))
  let es := if p.stack i != 0 then node p k b i 1 :: node p k b i (-1) :: a.1 else a.1
  ⟨es,⟨post,pre⟩⟩

def reverseUpdate (p : Net) (d : Pivots) (j : Nat) (post : Messages) :=
  let i := p.n-j
  let a := post[i]!
  let h := post[i+1]!
  post.set! i (signs fun s =>
    mapE (solve d.right[i]!) (plus (pick a s) (pick h (-s)) (p.link (i+1))))

def finish (p : Net) (d : Pivots) (k : Nat) (b : Array Bands)
    (pre post : Messages) (es0 : List Edge) : Option (List Edge) := do
  let box := boxes p b
  let speedOf := mapE (times (factor p k))
  let mut es := es0
  for i in (List.range' 1 p.n) do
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

def action (p : Net) (d : Pivots) (k : Nat) (b : Array Bands) (i : Nat) (a : State) :
    Option (ForInStep State) :=
  if p.stack i != 0 then some (.yield ⟨node p k b i 1 :: node p k b i (-1) :: a.1,
    (update p d k b i a).2⟩) else some (.yield ⟨a.1,(update p d k b i a).2⟩)

theorem actionEq (p : Net) (d : Pivots) (k : Nat) (b : Array Bands) :
    action p d k b = fun i a => some (ForInStep.yield (update p d k b i a)) := by
  funext i a
  simp only [action,update]
  split <;> rfl

def loops (p : Net) (d : Pivots) (k : Nat) (raw : Slab) : Option (List Edge) := do
  guard (raw.size == p.initialK.size && k < 1500*p.m)
  guard (raw.all fun f => -2*S < f.lo.low && f.hi.high < 2*S)
  let b := unpackK p k raw
  let r ← forIn (List.range' 1 p.n) (initial p k)
    (fun i a => some (ForInStep.yield (update p d k b i a)))
  match r with
  | ⟨es,⟨post,pre⟩⟩ =>
    let x ← forIn (List.range' 0 p.n) post
      (fun j a => some (ForInStep.yield (reverseUpdate p d j a)))
    finish p d k b pre x es

theorem eq (p : Net) (d : Pivots) (k : Nat) (raw : Slab) :
    inspect p d k raw = loops p d k raw := by
  rw [inspectEq]
  simp only [loops]
  rw [← actionEq]
  rfl

#print axioms eq
end Delay.Path.Inspect
