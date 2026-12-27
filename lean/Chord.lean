import Channel
namespace Delay.Path

theorem squarePos (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using this

theorem twoSides (x : Int) : hinge x+hinge (-x)=sq x := by
  by_cases h : 0 ≤ x
  · simp [hinge,sq,Int.max_eq_right h,Int.max_eq_left (show -x ≤ 0 by omega)]
  simp [Int.neg_mul,Int.mul_neg,hinge,sq,Int.max_eq_left (show x ≤ 0 by omega),Int.max_eq_right (show 0 ≤ -x by omega)]

theorem variance (a b x y : Int) :
    (a+b)*(a*sq x+b*sq y)-sq (a*x+b*y)=a*b*sq (y-x) := by
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm]
  omega

variable {a b : Int}
theorem convexHinge (u : 0 ≤ a) (v : 0 ≤ b) (x y : Int) :
    hinge (a*x+b*y) ≤ (a+b)*(a*hinge x+b*hinge y) := by
  let p := max 0 x
  let q := max 0 y
  have d := Int.mul_le_mul_of_nonneg_left (show x ≤ p by unfold p; omega) u
  have e := Int.mul_le_mul_of_nonneg_left (show y ≤ q by unfold q; omega) v
  apply Int.le_trans (squareMono (Int.add_le_add d e))
  have h := Int.add_nonneg (Int.mul_nonneg u (show 0 ≤ p by unfold p; omega))
    (Int.mul_nonneg v (show 0 ≤ q by unfold q; omega))
  rw [show hinge (a*p+b*q)=sq (a*p+b*q) by unfold hinge; rw [Int.max_eq_right h]]
  have w := variance a b p q
  have := Int.mul_nonneg (Int.mul_nonneg u v) (squarePos (q-p))
  change _ ≤ (a+b)*(a*sq p+b*sq q)
  omega

theorem chordDeficit (u : 0 ≤ a) (v : 0 ≤ b) (x y : Int) :
    (a+b)*(a*hinge x+b*hinge y)-hinge (a*x+b*y) ≤ a*b*sq (y-x) := by
  have h := convexHinge u v (-x) (-y)
  rw [Int.mul_neg,Int.mul_neg,← Int.neg_add] at h
  rw [← variance,← twoSides,← twoSides,← twoSides]
  simp only [Int.mul_add] at h ⊢
  omega

theorem amgm (a b : Int) : 4*(a*b) ≤ sq (a+b) := by
  have h := squarePos (a-b)
  simp only [sq,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm b a] at h ⊢
  omega

theorem squareCap {x d : Int} (h : absI x ≤ d) : sq x ≤ sq d := by
  unfold absI at h
  have := Int.mul_nonneg (show 0 ≤ d-x by omega) (show 0 ≤ d+x by omega)
  simp only [sq,Int.mul_add,Int.sub_mul,Int.mul_comm x d] at this ⊢
  omega

theorem deficit {x y P D : Int} (u : 0 ≤ a) (v : 0 ≤ b) (p : 0 ≤ P)
    (l : x ≤ P) (r : y ≤ P) (w : absI (y-x) ≤ D) :
    4*((a+b)*(a*hinge x+b*hinge y)-hinge (a*x+b*y)) ≤
      sq (a+b)*min (sq D) (4*sq P) := by
  have h := chordDeficit u v x y
  have z := Int.mul_le_mul_of_nonneg_left (squareCap w) (Int.mul_nonneg u v)
  have t := Int.mul_le_mul_of_nonneg_right (amgm a b) (squarePos D)
  rw [Int.mul_assoc] at t
  have f := Int.mul_le_mul_of_nonneg_left (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left (squareMono l) u)
    (Int.mul_le_mul_of_nonneg_left (squareMono r) v)) (Int.add_nonneg u v)
  rw [← Int.add_mul,show hinge P=sq P by unfold hinge; rw [Int.max_eq_right p],
    ← Int.mul_assoc,← sq] at f
  have g : 0 ≤ hinge (a*x+b*y) := squarePos _
  by_cases e : sq D ≤ 4*sq P
  · rw [Int.min_eq_left e]; omega
  rw [Int.min_eq_right (by omega),Int.mul_left_comm]
  omega

#print axioms convexHinge
#print axioms chordDeficit
#print axioms deficit
end Delay.Path
