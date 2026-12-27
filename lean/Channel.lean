import Path
namespace Delay.Path
def diffH (x w : Int) := hinge x - hinge (x-w)
theorem squareMono {x y : Int} (h : x ≤ y) : hinge x ≤ hinge y :=
  Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)

theorem increase {x y w : Int} (h : x ≤ y) (hw : 0 ≤ w) :
    diffH x w ≤ diffH y w := by
  unfold diffH
  by_cases z : x ≤ 0
  · have := squareMono (show y-w ≤ y by omega)
    rw [show hinge x = 0 by simp [hinge,sq,Int.max_eq_left z],
      show hinge (x-w) = 0 by simp [hinge,sq,Int.max_eq_left (show x-w ≤ 0 by omega)]]
    omega
  by_cases u : y ≤ w
  · have := squareMono h
    rw [show hinge (x-w) = 0 by simp [hinge,sq,Int.max_eq_left (show x-w ≤ 0 by omega)],
      show hinge (y-w) = 0 by simp [hinge,sq,Int.max_eq_left (show y-w ≤ 0 by omega)]]
    omega
  have b : hinge x - hinge (x-w) ≤ 2*(y*w)-w*w := by
    by_cases k : w ≤ x
    · have := Int.mul_le_mul_of_nonneg_right h hw
      simp only [hinge,sq,Int.max_eq_right (show 0 ≤ x by omega),
        Int.max_eq_right (show 0 ≤ x-w by omega),Int.sub_mul,Int.mul_sub,Int.mul_comm w x]
      omega
    have := Int.mul_le_mul_of_nonneg_right (show w ≤ y by omega) hw
    have t := squareMono (show x ≤ w by omega)
    simp only [hinge,sq,Int.max_eq_right (show 0 ≤ x by omega),Int.max_eq_right hw,
      Int.max_eq_left (show x-w ≤ 0 by omega),Int.zero_mul] at t ⊢
    omega
  have r : hinge y - hinge (y-w) = 2*(y*w)-w*w := by
    simp only [hinge,sq,Int.max_eq_right (show 0 ≤ y by omega),
      Int.max_eq_right (show 0 ≤ y-w by omega),Int.sub_mul,Int.mul_sub,Int.mul_comm w y]
    omega
  omega

def weighted (w p q x : Int) := w*(hinge (x+q)-hinge (x+p))

theorem positiveDiff {p q x y : Int} (h : x ≤ y) (b : p ≤ q) :
    hinge (x+q)-hinge (x+p) ≤ hinge (y+q)-hinge (y+p) := by
  have z := increase (show x+q ≤ y+q by omega) (show 0 ≤ q-p by omega)
  rwa [diffH,diffH,show x+q-(q-p)=x+p by omega,show y+q-(q-p)=y+p by omega] at z

theorem moveUp {w p q x y : Int} (b : 0 ≤ w*(q-p)) (h : x ≤ y) :
    weighted w p q x ≤ weighted w p q y := by
  unfold weighted
  by_cases a : 0 < w
  · have e := Int.le_of_mul_le_mul_left (show w*0 ≤ w*(q-p) by omega) a
    exact Int.mul_le_mul_of_nonneg_left (positiveDiff h (by omega)) (by omega)
  by_cases e : w = 0
  · simp [e]
  have u : q ≤ p := by
    apply Int.le_of_not_gt
    intro k
    have := Int.mul_neg_of_neg_of_pos (show w < 0 by omega) (show 0 < q-p by omega)
    omega
  have := positiveDiff h u
  exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)

theorem moveDown {w p q x y : Int} (b : w*(q-p) ≤ 0) (h : y ≤ x) :
    weighted w p q x ≤ weighted w p q y := by
  have z := moveUp (w := -w) (p := p) (q := q) (by rw [Int.neg_mul]; omega) h
  simp only [weighted,Int.neg_mul] at z ⊢
  omega

theorem hingeScale {c : Int} (p : 0 < c) (x : Int) : hinge (c*x) = c*c*hinge x := by
  by_cases z : 0 ≤ x
  · simp only [hinge,sq,Int.max_eq_right z,Int.max_eq_right (Int.mul_nonneg (Int.le_of_lt p) z)]
    ac_rfl
  have l := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (Int.le_of_lt p)
  rw [Int.mul_zero] at l
  simp [hinge,sq,Int.max_eq_left l,Int.max_eq_left (show x ≤ 0 by omega)]

theorem weightedScale {c : Int} (h : 0 < c) (w p q x : Int) :
    weighted w (c*p) (c*q) (c*x) = c*c*weighted w p q x := by
  unfold weighted
  rw [← Int.mul_add,← Int.mul_add,hingeScale h,hingeScale h,← Int.mul_sub,Int.mul_left_comm]

-- Choice of signed diffusion bounds, valid even in reverse conduction.
theorem diffusion {w p q u v : Int} (x : Int)
    (l : w*u ≤ w*p) (r : w*q ≤ w*v) :
    weighted w p q x ≤ weighted w u v x := by
  have mono (a b : Int) (h : w*a ≤ w*b) : w*hinge (x+a) ≤ w*hinge (x+b) := by
    by_cases k : 0 < w
    · have := Int.le_of_mul_le_mul_left h k
      exact Int.mul_le_mul_of_nonneg_left (squareMono (by omega)) (by omega)
    by_cases z : w = 0
    · simp [z]
    have := Int.le_of_mul_le_mul_left (show -w*b ≤ -w*a by simp only [Int.neg_mul]; omega)
      (show 0 < -w by omega)
    exact Int.mul_le_mul_of_nonpos_left (by omega) (squareMono (by omega))
  have := mono _ _ l
  have := mono _ _ r
  simp only [weighted,Int.mul_sub]
  omega

#print axioms increase
#print axioms moveUp
#print axioms moveDown
#print axioms weightedScale
#print axioms diffusion
end Delay.Path
