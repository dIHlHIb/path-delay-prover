import FluxProof
namespace Delay.Path

def rising (p : Net) (k : Nat) := decide ((k:Int) < 10*p.m)
def factor (p : Net) (k : Nat) : Edge :=
  if rising p k then mapE (· * (S/10000)) p.duration else (S,S)
def inputSlope (p : Net) (k : Nat) : Int := if rising p k then S/10 else 0

-- Full rise time in fs is t/n. The clock rate is rho/(n*S).
structure Duration (p : Net) where
  t : Int
  n : Int
  pos : 0 < n
  range : Within p.duration t n

namespace Duration
variable {p : Net} (d : Duration p)

def rho (k : Nat) := if rising p k then d.t*(S/10000) else S*d.n

theorem rate (ok : p.valid = true) (k : Nat) :
    0 ≤ d.rho k ∧ Within (factor p k) (d.rho k) d.n := by
  unfold rho factor
  split
  · have l := Int.mul_le_mul_of_nonneg_right d.range.1 (by decide : 0 ≤ S/10000)
    have u := Int.mul_le_mul_of_nonneg_right d.range.2 (by decide : 0 ≤ S/10000)
    have w : 0 ≤ p.duration.1 := by
      simp only [Net.valid,inRange,Bool.and_eq_true,decide_eq_true_eq] at ok
      omega
    rw [Int.mul_right_comm p.duration.1] at l
    rw [Int.mul_right_comm p.duration.2] at u
    exact ⟨Int.le_trans (Int.mul_nonneg (Int.mul_nonneg w (by decide)) (Int.le_of_lt d.pos)) l,l,u⟩
  exact ⟨Int.mul_nonneg (by decide) (Int.le_of_lt d.pos),Int.le_refl _,Int.le_refl _⟩
#print axioms rate
end Duration

namespace Bias
variable (q : Bias)

def unit := (q.l+q.h)*(q.l+q.h)*(100*S)*((q.a+q.b)*sq (q.a+q.b))

theorem unitPos : 0 < q.unit :=
  Int.mul_pos (Int.mul_pos (Int.mul_pos q.weight q.weight) (by decide))
    (Int.mul_pos q.total (Int.mul_pos q.total q.total))

theorem units (e : Edge) : q.bound e = q.unit*linear q.a q.b e := by
  unfold bound scaleCurrent linearValue unit linear
  ac_rfl

theorem timed {p : Net} (d : Duration p) (k : Nat) (ok : p.valid = true)
    {s x : Int} {e : Edge} (h : s*x ≤ q.bound e) :
    s*(d.rho k*x) ≤ d.n*S*q.bound (mapE (times (factor p k)) e) := by
  obtain ⟨z,f⟩ := d.rate ok k
  have l := Int.mul_le_mul_of_nonneg_left h z
  have u := Int.mul_le_mul_of_nonneg_left (timesLine (Int.le_of_lt d.pos) f q.pa q.pb e)
    (Int.le_of_lt q.unitPos)
  rw [units,Int.mul_left_comm _ s,Int.mul_left_comm _ q.unit] at l
  rw [units,Int.mul_left_comm (d.n*S)]
  exact Int.le_trans l u

theorem source {p : Net} (d : Duration p) (k : Nat) (ok : p.valid = true)
    {s x A Z H : Int} {e : Edge} (pa : 0 < A) (pz : 0 < Z)
    (eq : (d.n*q.unit)*H = A*Z*(d.rho k*x)) (h : s*x ≤ q.bound e) :
    s*H ≤ A*S*Z*linear q.a q.b (mapE (times (factor p k)) e) := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos d.pos q.unitPos)
  rw [Int.mul_left_comm _ s,eq,Int.mul_left_comm s (A*Z)]
  have u := Int.mul_le_mul_of_nonneg_left (q.timed d k ok h) (Int.le_of_lt (Int.mul_pos pa pz))
  rw [units] at u
  apply Int.le_trans u
  apply (show ∀ x y : Int, x=y → x≤y by intros; omega)
  ac_rfl

#print axioms unitPos
#print axioms timed
#print axioms source
end Bias
end Delay.Path
