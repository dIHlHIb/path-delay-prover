import Wave
namespace Delay.Wave
variable {v : Wave} {i : Nat}

def sample (v : Wave) (i : Nat) (r n t : Int) := v.lo i t (r*n) n

namespace Speed
variable (s : Speed v i)

theorem cell {t j m n r : Int} (p : 0 < r) (a : 0 < n) (b : 0 < m)
    (u : 0 ≤ t) (w : 0 ≤ j) (k : Int) (pk : 0 < k)
    (l : n ≤ k) (_h : m ≤ k) (lo : -(k) ≤ t*m-j*n) (hi : t*m-j*n ≤ k) :
    m*v.sample i r n t-n*v.sample i r m j ≤ (s.L+1)*k := by
  have q := s.rate t (r*n) n j (r*m) m u (Int.mul_pos p a) a w (Int.mul_pos p b) b
  have z : absI (t*(r*m)-j*(r*n)) ≤ r*k := by
    rw [Int.mul_left_comm t r,Int.mul_left_comm j r,← Int.mul_sub]
    have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt p)
    have := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt p)
    simp only [Int.mul_neg] at *
    unfold absI; omega
  have y := Int.le_trans q (Int.mul_le_mul_of_nonneg_left z
    (Int.mul_nonneg s.pos (Int.le_of_lt (Int.mul_pos a b))))
  have g := Int.mul_le_mul_of_nonneg_left (show 1 ≤ r by omega)
    (Int.mul_nonneg s.pos (Int.le_of_lt pk))
  rw [Int.mul_one] at g
  have f : m*v.sample i r n t-n*v.sample i r m j-n ≤ s.L*k := by
    apply Int.le_of_mul_le_mul_right _ (Int.mul_pos (Int.mul_pos p a) (Int.mul_pos p b))
    apply Int.le_trans y
    have e := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt (Int.mul_pos p (Int.mul_pos a b)))
    rw [show s.L*(n*m)*(r*k)=s.L*k*(r*(n*m)) by ac_rfl,
      show s.L*k*(r*n*(r*m))=s.L*k*r*(r*(n*m)) by ac_rfl]
    exact e
  rw [Int.add_mul,Int.one_mul]
  omega

def signal (r : Int) (p : 0 < r) : Signal where
  val := v.sample i r
  B := s.L+1
  pos := by have := s.pos; omega
  zero := fun n h => s.zero _ _ (Int.mul_pos p h) h
  step := by
    intro n t pn pt
    have a := s.cell p pn pn (show 0 ≤ t+1 by omega) pt n pn (Int.le_refl _) (Int.le_refl _)
      (by rw [Int.add_mul,Int.one_mul]; omega) (by rw [Int.add_mul,Int.one_mul]; omega)
    have b := s.cell p pn pn pt (show 0 ≤ t+1 by omega) n pn (Int.le_refl _) (Int.le_refl _)
      (by rw [Int.add_mul,Int.one_mul]; omega) (by rw [Int.add_mul,Int.one_mul]; omega)
    rw [← Int.mul_sub,Int.mul_comm _ n] at a b
    have := Int.le_of_mul_le_mul_left a pn
    have := Int.le_of_mul_le_mul_left b pn
    omega
  agree := by
    intro n m t j pn lt pt pj l h
    rw [Int.add_mul,Int.one_mul] at h
    have pm : 0 < m := by omega
    have a := s.cell p pn pm pt pj m pm (by omega) (by omega) (by omega) (by omega)
    have b := s.cell p pm pn pj pt m pm (by omega) (by omega) (by omega) (by omega)
    omega

#print axioms cell
#print axioms signal
end Speed
end Delay.Wave
