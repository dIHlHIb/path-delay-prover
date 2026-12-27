import PivotRight
import Elimination
namespace Delay.Path

theorem loads {p : Net} (ok : p.valid = true) (i : Nat) (a : 1 ≤ i) (b : i ≤ p.n) :
    0 ≤ p.link i ∧ 0 < (p.cap i).1 ∧ (p.cap i).1 ≤ (p.cap i).2 ∧
    p.link i + p.link (i+1) < (p.cap i).1 := by
  simp only [Net.valid,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 (i-1) (List.mem_range.mpr (by omega))
  simp only [show i-1+1=i by omega,inRange,Bool.and_eq_true,decide_eq_true_eq] at h
  have l : p.link i = (p.g i).link*milli := by
    simp [Net.link,show i ≠ 0 by omega,show ¬i>p.n by omega]
  refine ⟨?_,?_,?_,h.1.1.2⟩
  · rw [l]; exact Int.mul_nonneg (by omega) (by decide)
  · exact Int.mul_pos (show 0 < (p.g i).load.1 by omega) (by decide : 0 < milli)
  exact Int.mul_le_mul_of_nonneg_right (show (p.g i).load.1 ≤ (p.g i).load.2 by omega)
    (by decide : 0 ≤ milli)

theorem lastLink (p : Net) : p.link (p.n+1) = 0 := by simp [Net.link]

-- C is measured in units of 1/(AS) fF. y is the derivative vector
-- including the known input at index 0. H is the scaled row source.
structure RowSystem (p : Net) where
  A : Int
  C : Nat → Int
  y : Nat → Int
  H : Nat → Int
  pos : 0 < A
  load : ∀ i, 1 ≤ i → i ≤ p.n → Within (p.cap i) (C i) A
  law : ∀ i, 1 ≤ i → i ≤ p.n →
    p.link i*A*y (i-1)+C i*y i+p.link (i+1)*A*y (i+1) = H i

namespace RowSystem
variable {p : Net} (q : RowSystem p)

theorem links (ok : p.valid = true) (i : Nat) (a : 1 ≤ i) :
    0 ≤ p.link i := by
  by_cases b : i ≤ p.n
  · exact (loads ok i a b).1
  simp [Net.link,show i>p.n by omega]

theorem dom (ok : p.valid = true) {i : Nat} (a : 1 ≤ i) (b : i ≤ p.n) :
    p.link i*q.A+p.link (i+1)*q.A < q.C i := by
  rw [← Int.add_mul]
  exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right (loads ok i a b).2.2.2 q.pos)
    (q.load i a b).1

def front : Nat → Message
  | 0 => Message.boundary (q.y 0)
  | i+1 => (front i).eliminate (p.link (i+1)*q.A) (q.C (i+1)) (q.H (i+1))

def back : Nat → Message
  | 0 => Message.boundary (q.y (p.n+1))
  | j+1 => (back j).eliminate (p.link (p.n-j+1)*q.A) (q.C (p.n-j)) (q.H (p.n-j))

#print axioms dom
end RowSystem
#print axioms loads
end Delay.Path
