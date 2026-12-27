import Sampling
namespace Delay
variable {x : Signal} {v : Values} {i : Nat} {r : Int} {k : Nat} {b : Slab}
  {l h : Int}

theorem forced (p : 0 < r) (e : Reads x v i r) (z : Tube (v.trace l h) k b)
    (a : i < b.size) {q : Int} (hq : 0 ≤ q) (le : q ≤ r)
    (u : above b[i]!.lo r q = true) (n : Int) (pn : 0 < n) :
    x.touch n ((k*r+q)*n) := by
  rw [getElem!_pos b i a] at u
  simp only [above,decide_eq_true_eq] at u
  have w := (z i a (r-q) q (by omega) hq (by omega)).1
  have m := Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_trans (Int.le_of_lt u) w)
    (Int.le_of_lt pn)) (e.lower k n q pn hq le)
  rw [Int.mul_left_comm n] at m
  have := Int.le_of_mul_le_mul_left m (Int.mul_pos p p)
  have := x.pos
  unfold Signal.touch
  omega

theorem separated (p : 0 < r) (e : Reads x v i r) (z : Tube (v.trace l h) k b)
    (a : i < b.size) {q : Int} (hq : 0 < q) (le : q ≤ r)
    (u : below b[i]!.hi r q = true) {n j : Int} (pn : 0 < n)
    (hj : 0 ≤ j) (lj : j ≤ q*n) :
    r*r*(x.val n (k*r*n+j)-x.B) ≤ n*(r*r*half-1) := by
  rw [getElem!_pos b i a] at u
  have t := Int.le_trans lj (Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt pn))
  have w := (z i a (r*n-j) j (by omega) hj (by have := Int.mul_pos p pn; omega)).2
  have m := Int.le_trans (e.upper k n j pn hj t) (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans w (prefixGap p hq hj lj u)) (Int.le_of_lt pn))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pn pn)
  rw [show n*n*(r*r*(x.val n (k*r*n+j)-x.B)) =
    r*n*(r*n)*(x.val n (k*r*n+j)-x.B) by ac_rfl,Int.mul_assoc n n (n*_),
    ← Int.mul_assoc n n (r*r*half-1)]
  exact m

theorem fall (x : Signal) {n u w : Int} (pn : 0 < n) (hu : 0 ≤ u) (hw : u ≤ w) :
    x.val n u ≤ x.val n w + x.B*(w-u) := by
  have aux (j : Nat) : x.val n u ≤ x.val n (u+j)+x.B*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := (x.step n (u+j) pn (by omega)).1
      rw [Int.ofNat_succ,← Int.add_assoc,Int.mul_add,Int.mul_one]
      omega
  have z := aux (w-u).toNat
  rwa [Int.toNat_of_nonneg (by omega),show u+(w-u)=w by omega] at z

theorem clearStart (p : 0 < r) (e : Reads x v i r) (z : Tube (v.trace l h) k b)
    (a : i < b.size) {q : Int} (u : below b[i]!.hi r q = true)
    {n : Int} (pn : 0 < n) : x.val n (k*r*n) ≤ n*half-n+x.B := by
  rw [getElem!_pos b i a] at u
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at u
  have m := e.upper k n 0 pn (Int.le_refl _) (Int.le_of_lt (Int.mul_pos p pn))
  have w := (z i a (r*n-0) 0 (Int.le_of_lt (by rw [Int.sub_zero]; exact Int.mul_pos p pn))
    (by decide) (by rw [Int.sub_zero,Int.add_zero]; exact Int.mul_pos p pn)).2
  have d := Int.le_trans m (Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt pn))
  simp only [Int.add_zero,Curve.eval,Int.sub_zero,Int.mul_zero,Int.zero_mul] at d
  rw [Int.mul_left_comm n] at d
  have := Int.le_of_mul_le_mul_left d (Int.mul_pos (Int.mul_pos p pn) (Int.mul_pos p pn))
  have := Int.mul_le_mul_of_nonneg_left (show b[i].hi.a ≤ half-1 by omega) (Int.le_of_lt pn)
  rw [Int.mul_sub,Int.mul_one] at this
  omega

#print axioms forced
#print axioms separated
#print axioms fall
#print axioms clearStart
end Delay
