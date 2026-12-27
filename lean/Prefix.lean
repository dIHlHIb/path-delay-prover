import Path
namespace Delay

def restrictCurve (f : Curve) (r q : Int) : Curve :=
  ⟨r*r*f.a,r*((r-q)*f.a+q*f.b),f.eval (r-q) q⟩

theorem splitCurve (f : Curve) (r q a b : Int) :
    (restrictCurve f r q).eval a b = f.eval (r*a+(r-q)*b) (q*b) := by
  simp only [restrictCurve,Curve.eval,show (2:Int)=1+1 by decide,Int.one_mul,Int.mul_one,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm]
  omega

theorem prefixShape (f : Curve) (r q n j : Int) :
    (restrictCurve f r q).eval (q*n-j) j = q*q*f.eval (r*n-j) j := by
  rw [splitCurve]
  have e : r*(q*n-j)+(r-q)*j = q*(r*n-j) := by
    rw [Int.mul_sub,Int.sub_mul,Int.mul_sub,Int.mul_left_comm r q]
    omega
  rw [e]
  simp only [Curve.eval,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem convexBound {f : Curve} {a b U : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : f.a ≤ U) (y : f.b ≤ U) (z : f.c ≤ U) :
    f.eval a b ≤ (a+b)*(a+b)*U := by
  have h := Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left x (Int.mul_nonneg ha ha))
    (Int.mul_le_mul_of_nonneg_left y (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 2) ha) hb)))
    (Int.mul_le_mul_of_nonneg_left z (Int.mul_nonneg hb hb))
  simp only [Curve.eval,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm b a,Int.mul_left_comm b a] at *
  omega

-- The strict integer tests give an explicit uniform separation.
theorem prefixGap {f : Curve} {r q n j : Int} (p : 0 < r) (hq : 0 < q)
    (hj : 0 ≤ j) (le : j ≤ q*n) (h : below f r q = true) :
    f.eval (r*n-j) j ≤ n*n*(r*r*half-1) := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
  have x := Int.mul_lt_mul_of_pos_left h.1.1 (Int.mul_pos p p)
  have y := Int.mul_lt_mul_of_pos_left h.1.2 p
  rw [← Int.mul_assoc r r half] at y
  have z := convexBound (f := restrictCurve f r q) (a := q*n-j) (b := j)
    (U := r*r*half-1) (by omega) hj (by unfold restrictCurve; dsimp; omega)
    (by unfold restrictCurve; dsimp; omega) (by unfold restrictCurve; dsimp; omega)
  rw [prefixShape,Int.sub_add_cancel] at z
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hq hq)
  rw [show q*n*(q*n)*(r*r*half-1)=q*q*(n*n*(r*r*half-1)) by ac_rfl] at z
  exact z

#print axioms splitCurve
#print axioms prefixShape
#print axioms convexBound
#print axioms prefixGap
end Delay
