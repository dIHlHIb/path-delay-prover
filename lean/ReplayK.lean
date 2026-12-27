import Path
namespace Delay.Path
def Net.initialK (p : Net) : Ends := Id.run do
  let mut vs := #[]
  for i in (List.range' 1 p.n) do
    vs := vs.push (0,0)
    if p.pair then vs := vs.push (0,0)
    if p.stack i != 0 then
      let a := if p.stack i == 1 then S else 0
      vs := vs.push (a,a)
      if p.pair && p.stack i == 1 then vs := vs.push (0,0)
  return vs

def pivotsK (p : Net) : Option Pivots := do
  guard p.valid
  let mut left := #[(0,0)]
  let mut right : Array Edge := Array.replicate (p.n+2) (0,0)
  let mut diag := right
  for i in (List.range' 1 p.n) do
    let v ← if i==1 then some (p.cap i) else reduce (p.cap i) (p.link i) left[i-1]!
    left := left.push v
  for j in (List.range' 0 p.n) do
    let i := p.n-j
    let d := right[i+1]!
    right := right.set! i (← reduce (p.cap i) (p.link (i+1)) d)
    diag := diag.set! i (← reduce left[i]! (p.link (i+1)) d)
  return ⟨left,right,diag⟩

def unpackK (p : Net) (k : Nat) (b : Slab) : Array Bands := Id.run do
  let mut result : Array Bands := #[{x := ramp p.m k}]
  let mut j := 0
  for i in (List.range' 1 p.n) do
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

def inspectK (p : Net) (d : Pivots) (k : Nat) (raw : Slab) : Option (List Edge) := do
  guard (raw.size == p.initialK.size && k < 1500*p.m)
  guard (raw.all fun f => -2*S < f.lo.low && f.hi.high < 2*S)
  let b := unpackK p k raw
  let box := (Array.range (p.n+1)).map (tighten p b)
  let rising := decide ((k:Int) < 10*p.m)
  let speed := if rising then mapE (· * (S/10000)) p.duration else (S,S)
  let speedOf := mapE (times speed)
  let input := if rising then S/10 else 0
  let mut pre : Array Both := #[((-input,-input),(input,input))]
  let mut post : Array Both := Array.replicate (p.n+2) ((0,0),(0,0))
  let mut es : List Edge := []
  for i in (List.range' 1 p.n) do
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
  for j in (List.range' 0 p.n) do
    let i := p.n-j
    let a := post[i]!
    let h := post[i+1]!
    post := post.set! i (signs fun s =>
      mapE (solve d.right[i]!) (plus (pick a s) (pick h (-s)) (p.link (i+1))))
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


def slabK (p : Net) : Margins :=
  match pivotsK p with
  | none => fun _ _ => none
  | some d => inspectK p d

theorem initialEq (p : Net) : p.initial = p.initialK := by
  unfold Net.initial Net.initialK
  simp only [Std.Range.forIn_eq_forIn_range',Std.Range.size,Nat.add_sub_cancel,Nat.sub_zero,Nat.div_one]

theorem pivotsEq (p : Net) : pivots p = pivotsK p := by
  unfold pivots pivotsK
  simp only [Std.Range.forIn_eq_forIn_range',Std.Range.size,Nat.add_sub_cancel,Nat.sub_zero,Nat.div_one]

theorem unpackEq (p : Net) (k : Nat) (b : Slab) : unpack p k b = unpackK p k b := by
  unfold unpack unpackK
  simp only [Std.Range.forIn_eq_forIn_range',Std.Range.size,Nat.add_sub_cancel,Nat.sub_zero,Nat.div_one]

theorem inspectEq (p : Net) (d : Pivots) (k : Nat) (b : Slab) :
    inspect p d k b = inspectK p d k b := by
  unfold inspect inspectK
  simp only [initialEq,unpackEq,Std.Range.forIn_eq_forIn_range',Std.Range.size,Nat.add_sub_cancel,
    Nat.sub_zero,Nat.div_one]

theorem slabEq (p : Net) : slab p = slabK p := by
  unfold slab slabK
  rw [pivotsEq]
  have e : inspect p = inspectK p := by funext d k b; exact inspectEq _ _ _ _
  rw [e]
  cases pivotsK p <;> rfl

#print axioms initialEq
#print axioms slabEq
end Delay.Path
