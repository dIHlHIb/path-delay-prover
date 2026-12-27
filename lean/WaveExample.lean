import LineWave
import WaveEnd
namespace Delay.Sample

theorem rateLine (t d n j e m : Int) (hd : 0 < d) (hn : 0 < n)
    (he : 0 < e) (hm : 0 < m) :
    (m*(D*t*n/d) - n*(D*j*m/e) - n)*(d*e) ≤ D*(n*m)*absI (t*e-j*d) := by
  have a := Int.mul_le_mul_of_nonneg_left (Int.ediv_mul_le (D*t*n) (Int.ne_of_gt hd))
    (Int.le_of_lt (Int.mul_pos hm he))
  have b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (Int.lt_ediv_add_one_mul_self (D*j*m) he))
    (Int.le_of_lt (Int.mul_pos hn hd))
  have x : t*e-j*d ≤ absI (t*e-j*d) := by unfold absI; omega
  have y := Int.mul_le_mul_of_nonneg_left x (Int.mul_nonneg (show 0 ≤ D by decide)
    (Int.le_of_lt (Int.mul_pos hn hm)))
  apply Int.le_trans _ y
  have z : m*(D*t*n/d) - n*(D*j*m/e) - n = m*(D*t*n/d) - n*(D*j*m/e+1) := by
    rw [Int.mul_add n,Int.mul_one]; omega
  rw [z,Int.sub_mul,Int.mul_sub]
  rw [show m*(D*t*n/d)*(d*e)=m*e*(D*t*n/d*d) by ac_rfl,
    show n*(D*j*m/e+1)*(d*e)=n*d*((D*j*m/e+1)*e) by ac_rfl,
    show D*(n*m)*(t*e)=m*e*(D*t*n) by ac_rfl,
    show D*(n*m)*(j*d)=n*d*(D*j*m) by ac_rfl]
  omega

def lineSpeed : lineWave.Speed early.out where
  L := D
  pos := by decide
  zero := by intros; simp [lineWave]
  rate := by
    intro t d n j e m _ hd hn _ he hm
    simp only [lineWave,hd,he,↓reduceIte]
    exact rateLine t d n j e m hd hn he hm

theorem waveExample :
    ∃ (f : First (lineSpeed.signal early.parts (by decide))) (l h : Int),
      FirstTouch _ f ∧ f.Round l h ∧ 4 ≤ l ∧ h ≤ 6 := by
  have q := slopes
  have s := start
  rw [← old,← exactLine] at q s
  exact waveWindow (w := early) (m := 1) (by decide) lineSpeed accepted q s

#print axioms rateLine
#print axioms lineSpeed
#print axioms waveExample
end Delay.Sample
