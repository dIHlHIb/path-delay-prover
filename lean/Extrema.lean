import Channel
namespace Delay.Path

def Device.live (d : Device) (r : Bool) (c g t : Int) :=
  weighted d.weight (c*(d.pol*endOf d.p r)) (c*(d.pol*endOf d.q r))
    (d.pol*(g-c*S)-t)

def Device.legal (d : Device) := d.pol = 1 ∨ d.pol = -1

variable {c g t l h : Int} {d : Device}

theorem endScale (d : Device) (r : Bool) (p : 0 < c) (u a : Int) :
    d.live r c (c*u) (c*a) =
      c*c*(d.weight*(hinge (d.pol*(u+endOf d.q r-S)-a)-hinge (d.pol*(u+endOf d.p r-S)-a))) := by
  unfold Device.live
  rw [← Int.mul_sub,Int.mul_left_comm d.pol c,← Int.mul_sub,weightedScale p]
  have e (v : Int) : d.pol*(u-S)-a+d.pol*v=d.pol*(u+v-S)-a := by
    simp only [Int.mul_sub,Int.mul_add]; omega
  rw [weighted,e,e]

theorem endpoint (r : Bool) (pol : d.legal) (p : 0 < c)
    (gl : c*l ≤ g) (gh : g ≤ c*h) (tl : c*d.low ≤ t) (th : t ≤ c*d.high) :
    d.live r c g t ≤ c*c*d.value r l h := by
  have z : d.weight*(c*(d.pol*endOf d.q r)-c*(d.pol*endOf d.p r)) =
      c*(d.pol*(d.weight*d.diff r)) := by
    rw [← Int.mul_sub,← Int.mul_sub,Int.mul_left_comm d.weight c,Int.mul_left_comm d.weight d.pol]
    rfl
  unfold Device.value
  by_cases a : 0 ≤ d.weight*d.diff r
  · have b := Int.mul_nonneg (Int.le_of_lt p) a
    rcases pol with k|k
    · simp only [a,decide_true,k,↓reduceIte,show (1:Int)>0 by decide,beq_self_eq_true]
      rw [← k,← endScale d r p]
      apply moveUp
      · rw [z,k,Int.one_mul]; exact b
      · rw [k,Int.one_mul,Int.one_mul]; omega
    simp only [a,decide_true,k,↓reduceIte,show ¬(-1:Int)>0 by decide,decide_false,Bool.false_eq_true,show (true == false) = false by decide]
    rw [← k,← endScale d r p]
    apply moveDown
    · rw [z,k,Int.neg_one_mul,Int.mul_neg]; omega
    · rw [k,Int.neg_one_mul,Int.neg_one_mul]; omega
  have b := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p)
    (show d.weight*d.diff r ≤ 0 by omega)
  rcases pol with k|k
  · simp only [a,decide_false,Bool.false_eq_true,k,↓reduceIte,show (1:Int)>0 by decide,decide_true,Bool.false_eq_true,show (false == true) = false by decide]
    rw [← k,← endScale d r p]
    apply moveDown
    · rw [z,k,Int.one_mul]; exact b
    · rw [k,Int.one_mul,Int.one_mul]; omega
  simp only [a,decide_false,Bool.false_eq_true,k,↓reduceIte,show ¬(-1:Int)>0 by decide,beq_self_eq_true]
  rw [← k,← endScale d r p]
  apply moveUp
  · rw [z,k,Int.neg_one_mul,Int.mul_neg]; omega
  · rw [k,Int.neg_one_mul,Int.neg_one_mul]; omega

#print axioms endScale
#print axioms endpoint
end Delay.Path
