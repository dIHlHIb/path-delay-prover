import MeshSignal
namespace Delay.Wave.Speed
variable {v : Wave} {i : Nat} (s : Speed v i)

theorem reads (r : Int) (p : 0 < r) : Reads (s.signal r p) v.readings i r where
  upper := by
    intro k n j pn hj _
    let t := (k:Int)*r*n+j
    let d := r*n
    have pd := Int.mul_pos p pn
    have c := Int.mul_pos (Int.mul_pos p p) pn
    have z : 0 ≤ t := Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega)
      (Int.le_of_lt p)) (Int.le_of_lt pn)) hj
    have h := (v.refineLo i t d n t d (r*r*n) z pd pn z pd c rfl).1
    have eq : r*r*n*n = d*d := by unfold d; ac_rfl
    rw [eq] at h
    have u := Int.le_trans h (v.ordered i t d (d*d) z pd (Int.mul_pos pd pd))
    have w := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt pn)
    rw [← Int.mul_assoc n (r*r*n),Int.mul_comm n (r*r*n),eq] at w
    simp only [signal,sample,Values.trace,readings,Int.sub_add_cancel,← Int.mul_assoc (k:Int)]
    apply Int.le_trans _ w
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (Int.mul_pos pd pd))
    unfold d t
    have := s.pos
    omega
  lower := by
    intro k n q pn hq _
    let t := (k:Int)*r+q
    have z : 0 ≤ t := Int.add_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt p)) hq
    have zz := Int.mul_nonneg z (Int.le_of_lt pn)
    have pd := Int.mul_pos p pn
    have c := Int.mul_pos (Int.mul_pos p p) pn
    have h := (v.refineLo i t r (r*r) (t*n) (r*n) (n*n) z p (Int.mul_pos p p)
      zz pd (Int.mul_pos pn pn) (by ac_rfl)).1
    have g := (v.refineLo i (t*n) (r*n) n (t*n) (r*n) (r*r*n) zz pd pn zz pd c rfl).2
    rw [show n*n*(r*r) = r*r*n*n by ac_rfl] at h
    have w := Int.le_of_lt (Int.lt_of_le_of_lt h g)
    rw [Int.mul_assoc n n,Int.mul_comm (r*r) n,Int.mul_assoc n (r*r)] at w
    have u := Int.le_of_mul_le_mul_left w pn
    simp only [signal,sample,Values.trace,readings,Int.sub_add_cancel]
    apply Int.le_trans u
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (Int.mul_pos p p))
    unfold t
    have := s.pos
    omega

#print axioms reads
end Delay.Wave.Speed
