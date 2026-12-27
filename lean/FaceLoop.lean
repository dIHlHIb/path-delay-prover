import InspectArrays
namespace Delay.Path.Inspect

structure Frame where
  p : Net
  d : Pivots
  k : Nat
  b : Array Bands
  pre : Messages
  post : Messages

namespace Frame
variable (f : Frame) (i : Nat) (s : Int)
def stage := f.b[i]!
def box := (boxes f.p f.b)[i]!
def timed (i : Nat) (s : Int) (g x z : Box) (j : Nat := 0) :=
  mapE (times (factor f.p f.k)) (flux f.p i s g x z j)
def face := (f.stage i).x.side s
def dist :=
  let c := f.p.link i
  let e := f.p.link (i+1)
  let v := zip3 ((f.stage i).y.side s) (f.face i s) ((f.stage (i+1)).x.side (-s))
      (fun y x n => up ((times (f.p.cap i) (s*(y-x))+dot (-s*e) n)*S) c)
  v.zip ((f.box (i-1)).side (-s)) (fun a z => max (s*z) a)
def shrink :=
  let prev := f.box (i-1)
  let bd := f.dist i s
  if bd.high < 145*(S/100) then narrow prev s bd else prev
def force := f.p.pair && i>1 && f.p.link i ≥ 15*milli
def prior (a : Box) :=
  let e := f.timed (i-1) (-s) (f.stage (i-2)).x a (f.stage (i-1)).z
  mapE (solve f.d.left[i-1]!) (plus e (pick f.pre[i-2]! s) (f.p.link (i-1)))
def follow :=
  let a := f.timed (i+1) (-s) (fixed (f.face i s)) (f.stage (i+1)).x (f.stage (i+1)).z
  mapE (solve f.d.right[i+1]!) (plus a (pick f.post[i+2]! s) (f.p.link (i+2)))
def useLeft :=
  let prev := f.box (i-1)
  let l := pick f.pre[i-1]! (-s)
  if f.force i then
    let u := f.shrink i s
    if u != prev then (u,f.prior i s u) else (u,l)
  else (prev,l)
def useRight :=
  if f.p.link (i+1) != 0 then f.follow i s else pick f.post[i+1]! (-s)
def xv :=
  let t := f.useLeft i s
  let a := f.timed i s t.1 (fixed (f.face i s)) (f.stage i).z
  mapE (solve f.d.diag[i]!) (plus (plus a t.2 (f.p.link i)) (f.useRight i s) (f.p.link (i+1)))
def y := (f.stage i).y.side s
def w := (f.stage i).w.side s
def adj := ((f.box (i-1)).side s).zip ((f.stage (i+1)).x.side s)
  (fun x z => dot (s*f.p.link i) x+dot (s*f.p.link (i+1)) z)
def yx := narrow (f.box i) (-s)
  ((f.adj i s).zip (f.y i s) (fun t r => solve (f.p.cap i) t-s*r)) true
def yz :=
  if f.p.stack i == 1 then narrow (f.stage i).z s
    ((f.w i s).zip (f.y i s) (fun r q => s*S+4*times (f.p.cap i) (s*(r-q))))
  else (f.stage i).z
def wx := narrow (f.box i) (-s)
  (zip3 (f.adj i s) ((f.stage i).z.side s) (f.w i s)
    (fun t z r => solve (f.p.cap i) (t+up (s*(z-S)) 4)-s*r))
def wz := narrow (f.stage i).z (-s)
  ((f.y i s).zip (f.w i s) (fun r q => -s*S+4*times (f.p.cap i) (s*(r-q))))
def yv := mapE (solve (f.p.cap i)) (f.timed i s (f.box (i-1)) (f.yx i s) (f.yz i s))
def wv := mapE (solve (f.p.cap i)) (f.timed i s (f.box (i-1)) (f.wx i s) (f.wz i s) 3)
def zv := mapE (4*·) (f.timed i s (f.box (i-1)) (f.box i) (fixed ((f.stage i).z.side s)) 2)

def gaps (es : List Edge) :=
  let a := gap (f.face i s) (2*f.p.m*s) (f.xv i s)::es
  if f.p.pair then
    let b := gap (f.y i s) (2*f.p.m*s) (f.yv i s)::a
    if f.p.stack i == 1 then gap (f.w i s) (2*f.p.m*s) (f.wv i s)::b else b
  else a

def body (p : Net) (d : Pivots) (k : Nat) (b : Array Bands) (pre post : Messages)
    (i : Nat) (s : Int) (es0 : List Edge) : Option (ForInStep (List Edge)) := do
  let box := boxes p b
  let speedOf := mapE (times (factor p k))
  let stage := b[i]!
  let prev := box[i-1]!
  let next := b[i+1]!.x
  let c := p.link i
  let e := p.link (i+1)
  let cap := p.cap i
  let mut es := es0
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
  return .yield es

def run (i : Nat) (es : List Edge) : Option (ForInStep (List Edge)) := do
  let z ← forIn [(-1:Int),1] es (body f.p f.d f.k f.b f.pre f.post i)
  return .yield z

theorem unfoldFinish (es : List Edge) :
    finish f.p f.d f.k f.b f.pre f.post es =
      forIn (List.range' 1 f.p.n) es f.run := by
  suffices finish f.p f.d f.k f.b f.pre f.post es = (forIn (List.range' 1 f.p.n) es f.run >>= fun z => some z) by rw [this]; cases forIn (List.range' 1 f.p.n) es f.run <;> rfl
  rfl

theorem branch {α : Type} {P : Prop} [Decidable P] {x y z : α}
    (l : P → x=z) (r : ¬P → y=z) : (if P then x else y) = z := by split <;> simp_all

set_option maxHeartbeats 1200000 in
theorem one (es : List Edge) :
    body f.p f.d f.k f.b f.pre f.post i s es = some (.yield (f.gaps i s es)) := by
  rw [body]
  dsimp only
  simp (config := {maxSteps := 300000}) only [gaps,yv,yz,xv,useLeft,useRight,force,shrink,dist,stage,box,face,Option.pure_def,Option.bind_eq_bind,Option.some_bind]
  repeat' (refine branch ?_ ?_ <;> intro m <;> first | simp only [if_pos m] | simp only [if_neg m] | skip)
  all_goals rfl
#print axioms one
#print axioms unfoldFinish
end Frame
end Delay.Path.Inspect
