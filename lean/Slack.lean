import Center
namespace Delay.Spline

theorem depth {a b A B C : Int} (ha : 0 < a) (hb : 0 ≤ b)
    (p : 0 ≤ A) (q : 1 ≤ B) (r : 1 ≤ C) :
    (a+b)*b ≤ a*a*A + 2*a*b*B + b*b*C ∧
    (0 < A → (a+b)*(a+b) ≤ a*a*A + 2*a*b*B + b*b*C) := by
  have aa := Int.le_of_lt (Int.mul_pos ha ha)
  have bb := Int.mul_nonneg hb hb
  have ab := Int.mul_nonneg (Int.le_of_lt ha) hb
  have c := Int.mul_le_mul_of_nonneg_left r bb
  have z := Int.mul_nonneg aa p
  have h := Int.mul_le_mul_of_nonneg_left q
    (Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) (Int.le_of_lt ha)) hb)
  rw [Int.mul_one,Int.mul_assoc 2] at h
  rw [Int.mul_one] at c
  rw [Int.mul_assoc 2 a b,Int.add_mul,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm b a]
  constructor
  · omega
  intro l
  have v := Int.mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) aa
  rw [Int.mul_one] at v
  omega

theorem absorb {a b A B C u v H : Int} (ha : 0 < a) (hb : 0 ≤ b)
    (p : 0 ≤ A) (q : 1 ≤ B) (r : 1 ≤ C)
    (hu : u ≤ H) (hv : v ≤ H) (hz : A = 0 → u ≤ 0)
    (k : 0 < H) (fine : 2*H ≤ a+b) :
    (a+b)*slope a b (u,v) ≤ (a+b)*(a+b)+2*H*(a*a*A+2*a*b*B+b*b*C) := by
  have l := depth ha hb p q r
  have s := Int.mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*b+1 by omega)
  have d : 0 ≤ a+b := by omega
  have hh : 0 ≤ 2*H := by omega
  by_cases h : A=0
  · have t := Int.mul_le_mul_of_nonneg_left (hz h) (show 0 ≤ 2*a-1 by omega)
    have w : slope a b (u,v) ≤ (a+b)+2*H*b := by
      rw [Int.mul_zero] at t
      rw [Int.add_mul _ _ H,Int.one_mul H,Int.mul_right_comm 2 b H] at s
      unfold slope; dsimp; omega
    have x := Int.mul_le_mul_of_nonneg_left w d
    rw [Int.mul_add (a+b) (a+b),Int.mul_left_comm (a+b) (2*H)] at x
    have y := Int.mul_le_mul_of_nonneg_left l.1 hh
    omega
  have t := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*a-1 by omega)
  have w : slope a b (u,v) ≤ 2*H*(a+b) := by
    have e : (2*a-1)*H+(2*b+1)*H = 2*H*(a+b) := by
      rw [← Int.add_mul,show 2*a-1+(2*b+1)=2*(a+b) by omega]; ac_rfl
    unfold slope; dsimp; omega
  have x := Int.mul_le_mul_of_nonneg_left w d
  rw [Int.mul_left_comm (a+b) (2*H)] at x
  have y := Int.mul_le_mul_of_nonneg_left (l.2 (by omega)) hh
  have := Int.mul_nonneg d d
  omega

#print axioms depth
#print axioms absorb
end Delay.Spline
