import Rounding
namespace Delay.First

variable {x : Signal} (f : First x) {v : Values} {i : Nat} {r l h : Int}

theorem exclude (p : 0 < r) (e : Reads x v i r) {k : Nat} {b : Slab}
    (a : i < b.size) (z : Tube (v.trace l h) k b)
    (start : f.Lower (k*r)) {q : Int} (hq : 0 ≤ q) (le : q ≤ r)
    (u : below b[i]!.hi r q = true) : f.Lower (k*r+q) := by
  by_cases zero : q = 0
  · simpa [zero] using start
  obtain ⟨n,d,pn,g⟩ := f.arbitrarily start (2*x.B) (by have := x.pos; omega)
    (max (6*x.B) (r*r*(3*x.B)))
  rw [Int.mul_assoc] at g
  have c := f.close n pn
  unfold Signal.touch at c
  have w : k*r*n ≤ f.atGrid n := by
    apply Int.le_of_not_gt
    intro y
    have := fall x pn (f.nonneg n pn) (Int.le_of_lt y)
    have := clearStart p e z a u pn
    omega
  apply f.single pn
  apply Int.le_of_not_gt
  intro j
  let t := f.atGrid n-k*r*n
  have b1 : 0 ≤ t := by unfold t; omega
  have b2 : t ≤ q*n := by rw [Int.add_mul] at j; unfold t; omega
  have s := separated p e z a (by omega) le u pn b1 b2
  rw [show k*r*n+t=f.atGrid n by unfold t; omega,Int.mul_sub n,Int.mul_one,
    Int.mul_left_comm n (r*r)] at s
  have m := Int.mul_le_mul_of_nonneg_left
    (show n*half ≤ (x.val n (f.atGrid n)-x.B)+3*x.B by omega)
    (Int.le_of_lt (Int.mul_pos p p))
  rw [Int.mul_add] at m
  omega

theorem passage (p : 0 < r) (e : Reads x v i r) (d : f.Round l h) :
    Passage (v.trace l h) i r := by
  refine ⟨d.pos,?_,?_⟩
  · intro k b a z g q hq le u
    exact (d.low _).mpr (f.exclude p e a z ((d.low _).mp g) hq le u)
  intro k b a z q hq le u
  apply (d.high _).mpr
  intro n pn
  have y : 0 ≤ (k:Int)*r := Int.mul_nonneg (by omega) (Int.le_of_lt p)
  exact f.least _ _ pn (Int.mul_nonneg (by omega) (Int.le_of_lt pn))
    (forced p e z a hq le u n pn)

#print axioms exclude
#print axioms passage
end Delay.First
