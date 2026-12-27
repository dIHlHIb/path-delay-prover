import Wave
import MovingExample
namespace Delay.Sample

theorem floorRefine (x t d n u v c : Int) (hd : 0 < d) (hv : 0 < v) (hc : 0 < c)
    (e : t*v = u*d) :
    c*(x*t*n/d) ≤ x*u*(c*n)/v ∧ x*u*(c*n)/v < c*(x*t*n/d+1) := by
  have eq : c*(x*t*n)*v = x*u*(c*n)*d := by
    rw [show c*(x*t*n)*v=x*(c*n)*(t*v) by ac_rfl,e]
    ac_rfl
  constructor
  · apply (Int.le_ediv_iff_mul_le hv).mpr
    apply Int.le_of_mul_le_mul_right _ hd
    rw [← eq,show c*(x*t*n/d)*v*d = c*(x*t*n/d*d)*v by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left
      (Int.ediv_mul_le _ (Int.ne_of_gt hd)) (Int.le_of_lt hc)) (Int.le_of_lt hv)
  apply (Int.ediv_lt_iff_lt_mul hv).mpr
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hd)
  rw [← eq,show c*(x*t*n/d+1)*v*d = c*((x*t*n/d+1)*d)*v by ac_rfl]
  exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_left
    (Int.lt_ediv_add_one_mul_self _ hd) hc) hv

theorem floorPair (x d : Int) (p : 0 < d) :
    x/d ≤ -((-x)/d) ∧ -((-x)/d) ≤ x/d+1 := by
  have a := Int.ediv_mul_le x (Int.ne_of_gt p)
  have b := Int.ediv_mul_le (-x) (Int.ne_of_gt p)
  have c := Int.lt_ediv_add_one_mul_self x p
  have e := Int.lt_ediv_add_one_mul_self (-x) p
  constructor
  · apply Int.le_of_mul_le_mul_right _ p
    rw [Int.neg_mul]
    omega
  have l : -((-x)/d)-1 < x/d+1 := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt p)
    rw [Int.sub_mul,Int.neg_mul,Int.one_mul]
    rw [Int.add_mul,Int.one_mul] at e
    omega
  omega

def lineWave : Wave where
  lo _ t d n := if 0 < d then D*t*n/d else D*t*d
  hi _ t d n := if 0 < d then -((-D)*t*n/d) else D*t*d
  ordered := by
    intro i t d n _ hd _
    simp only [hd,↓reduceIte,Int.neg_mul]
    exact (floorPair _ d hd).1
  refineLo := by
    intro i t d n u v c _ hd _ _ hv hc e
    simp only [hd,hv,↓reduceIte]
    exact floorRefine D t d n u v c hd hv hc e
  refineHi := by
    intro i t d n u v c _ hd _ _ hv hc e
    have z := floorRefine (-D) t d n u v c hd hv hc e
    rw [Int.mul_add,Int.mul_one] at z
    simp only [hd,hv,↓reduceIte,Int.mul_sub,Int.mul_neg,Int.mul_one]
    omega
  tight := by
    intro i t d n _ hd _
    simp only [hd,↓reduceIte,Int.neg_mul]
    exact (floorPair _ d hd).2

theorem exactLine : lineWave.readings = linear := by
  unfold Wave.readings linear
  congr 1
  all_goals
    funext i t d
    by_cases p : 0 < d
    · simp only [lineWave,p,↓reduceIte,← Int.mul_assoc,Int.mul_ediv_cancel _ (Int.ne_of_gt p)]
      all_goals simp only [Int.neg_mul,Int.neg_neg]
    · simp only [lineWave,p,↓reduceIte]

#print axioms floorRefine
#print axioms lineWave
#print axioms exactLine
end Delay.Sample
