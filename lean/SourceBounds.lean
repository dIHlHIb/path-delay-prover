import RowVoltage
namespace Delay.Path.RowSystem
open Message
variable {p : Net} {d : Pivots} {q : RowSystem p}

-- For a fixed point of the slab, l and r are its nonnegative weights.
-- The boundary at the far end is the zero derivative.
structure Sources (q : RowSystem p) where
  Z : Int
  l : Int
  r : Int
  input : Both
  currents : Nat → Both
  pos : 0 < Z
  left : 0 ≤ l
  right : 0 ≤ r
  start : ∀ s, s = -1 ∨ s = 1 → s*q.y 0 ≤ Z*linear l r (pick input s)
  stop : q.y (p.n+1) = 0
  drive : ∀ i, 1 ≤ i → i ≤ p.n → ∀ s, s = -1 ∨ s = 1 →
    s*q.H i ≤ q.A*S*Z*linear l r (pick (currents i) s)

namespace Sources
variable (u : Sources q)

def forward (d : Pivots) : Nat → Both
  | 0 => u.input
  | j+1 => signs fun s =>
    mapE (solve d.left[j+1]!) (plus (pick (u.currents (j+1)) s)
      (pick (forward d j) (-s)) (p.link (j+1)))

def reverseLine (d : Pivots) : Nat → Both
  | 0 => ((0,0),(0,0))
  | j+1 => signs fun s =>
    mapE (solve d.right[p.n-j]!) (plus (pick (u.currents (p.n-j)) s)
      (pick (reverseLine d j) (-s)) (p.link (p.n-j+1)))

theorem atSign {s : Int} (f : Int → Edge) (hs : s = -1 ∨ s = 1) :
    pick (signs f) s = f s := by
  rcases hs with rfl|rfl <;> rfl

theorem forwardBound (ok : pivots p = some d) (i : Nat) (h : i ≤ p.n)
    (s : Int) (hs : s = -1 ∨ s = 1) :
    (q.front i).cap u.Z u.l u.r s (pick (u.forward d i) s) := by
  induction i generalizing s with
  | zero => simpa [front,cap,boundary,forward] using u.start s hs
  | succ i ih =>
    obtain ⟨a,b⟩ := q.frontPath ok i (by omega)
    rw [forward,front,atSign _ hs]
    exact adjacent q.pos u.pos u.left u.right
      (links (Pass.equations ok).1 (i+1) (by omega)) a
      (q.load _ (by omega) h) (q.frontStep ok i h b)
      (u.drive _ (by omega) h s hs) (ih (by omega) (-s) (by omega))

theorem reverseBound (ok : pivots p = some d) (j : Nat) (h : j ≤ p.n)
    (s : Int) (hs : s = -1 ∨ s = 1) :
    (q.back j).cap u.Z u.l u.r s (pick (u.reverseLine d j) s) := by
  induction j generalizing s with
  | zero =>
    rcases hs with rfl|rfl <;> simp [back,cap,boundary,reverseLine,u.stop,pick,linear]
  | succ j ih =>
    obtain ⟨a,b⟩ := q.backPath ok j (by omega)
    have f := ((Pass.equations ok).2.2.2.2.2 (p.n-j) (by omega) (by omega)).1
    have c : Correction q.A (p.link (p.n-j+1)) (q.back j) (p.cap (p.n-j)) d.right[p.n-j]! :=
      .pivot _ (q.neighbor j b) f
    rw [reverseLine,back,atSign _ hs]
    exact adjacent q.pos u.pos u.left u.right
      (links (Pass.equations ok).1 _ (by omega)) a
      (q.load _ (by omega) (by omega)) c (u.drive _ (by omega) (by omega) s hs)
      (ih (by omega) (-s) (by omega))

#print axioms forwardBound
#print axioms reverseBound
end Sources
end Delay.Path.RowSystem
