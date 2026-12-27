import ClockRate
import SignedSolve
namespace Delay.Path

-- A simultaneous snapshot of all stages. The box functions describe
-- each gate, output and internal diffusion used for that current.
structure Snapshot {p : Net} (q : RowSystem p) where
  duration : Duration p
  k : Nat
  Z : Int
  a : Int
  b : Int
  gate : Nat → Box
  output : Nat → Box
  node : Nat → Box
  pos : 0 < Z
  left : 0 ≤ a
  right : 0 ≤ b
  drive : q.y 0 = Z*((a+b)*inputSlope p k)
  stop : q.y (p.n+1) = 0
  rows : ∀ i, 1 ≤ i → i ≤ p.n → ∃ w : Site p i (gate i) (output i) (node i),
    w.q.a = a ∧ w.q.b = b ∧
    (duration.n*w.q.unit)*q.H i = q.A*Z*(duration.rho k*w.total)

namespace Snapshot
variable {p : Net} {q : RowSystem p} (f : Snapshot q)

def currentAt (i : Nat) (s : Int) :=
  mapE (times (factor p f.k)) (flux p i s (f.gate i) (f.output i) (f.node i))

theorem currentBound (ok : p.valid = true) {i : Nat} (a : 1 ≤ i) (b : i ≤ p.n)
    {s : Int} (hs : s = -1 ∨ s = 1) :
    s*q.H i ≤ q.A*S*f.Z*linear f.a f.b (f.currentAt i s) := by
  obtain ⟨w,l,r,eq⟩ := f.rows i a b
  rw [← l,← r]
  exact w.q.source f.duration f.k ok q.pos f.pos eq (w.outputFlux hs)

def sources (ok : p.valid = true) : q.Sources where
  Z := f.Z
  l := f.a
  r := f.b
  input := let x := inputSlope p f.k; ((-x,-x),(x,x))
  currents := fun i => signs (f.currentAt i)
  pos := f.pos
  left := f.left
  right := f.right
  start := by
    intro s hs
    rw [f.drive]
    rcases hs with rfl|rfl <;> simp [pick,linear,Int.add_mul,Int.mul_neg,Int.mul_add]
  stop := f.stop
  drive := by
    intro i a b s hs
    rw [RowSystem.Sources.atSign _ hs]
    exact f.currentBound ok a b hs

theorem voltage {d : Pivots} (ok : pivots p = some d)
    {i : Nat} (a : 1 ≤ i) (b : i ≤ p.n) {s : Int} (hs : s = -1 ∨ s = 1) :
    s*q.y i ≤ f.Z*linear f.a f.b ((f.sources (Pass.equations ok).1).result d i s) :=
  (f.sources (Pass.equations ok).1).solveSigned ok a b hs

#print axioms currentBound
#print axioms sources
#print axioms voltage
end Snapshot
end Delay.Path
