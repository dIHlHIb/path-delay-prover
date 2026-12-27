import SplineRate
namespace Delay.Spline

theorem roundRate {x y d e n m L : Int} (hd : 0 < d) (he : 0 < e)
    (hn : 0 < n) (hm : 0 < m) (v : e*e*x-d*d*y ≤ L*(d*e)) :
    (m*(x*n/(d*d))-n*(y*m/(e*e))-n)*(d*e) ≤ L*(n*m) := by
  let X := x*n/(d*d)
  let Y := y*m/(e*e)
  have a : X*(d*d) ≤ x*n := Int.ediv_mul_le _ (Int.ne_of_gt (Int.mul_pos hd hd))
  have b : y*m ≤ (Y+1)*(e*e) := Int.le_of_lt (Int.lt_ediv_add_one_mul_self _ (Int.mul_pos he he))
  have c := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt (Int.mul_pos hm (Int.mul_pos he he)))
  have r := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt (Int.mul_pos hn (Int.mul_pos hd hd)))
  have w := Int.mul_le_mul_of_nonneg_left v (Int.le_of_lt (Int.mul_pos hn hm))
  rw [Int.mul_sub,show n*m*(e*e*x)=m*(e*e)*(x*n) by ac_rfl,
    show n*m*(d*d*y)=n*(d*d)*(y*m) by ac_rfl,
    show n*m*(L*(d*e))=L*(n*m)*(d*e) by ac_rfl] at w
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos hd he)
  change (m*X-n*Y-n)*(d*e)*(d*e) ≤ _
  rw [show m*X-n*Y-n = m*X-n*(Y+1) by rw [Int.mul_add n,Int.mul_one]; omega,
      Int.sub_mul,Int.sub_mul,
      show m*X*(d*e)*(d*e)=m*(e*e)*(X*(d*d)) by ac_rfl,
      show n*(Y+1)*(d*e)*(d*e)=n*(d*d)*((Y+1)*(e*e)) by ac_rfl]
  omega

theorem hasSpeed (x : Spline) (i N : Nat) (init : (x.f 0 i).a = 0)
    (tail : ∀ k, N ≤ k → ∃ v, x.f k i = flat v) : Nonempty (x.wave.Speed i) := by
  obtain ⟨M,p,h⟩ := x.bounded i N tail
  refine ⟨⟨2*M,by omega,?_,?_⟩⟩
  · intro d n hd _
    have z := x.localValue 0 i d 0 hd (Int.le_refl _) hd
    simp [Curve.eval,init] at z
    simp [wave,z]
  intro t d n j e m ht hd hn hj he hm
  have v := velocity h t d j e ht hd hj he
  rw [Int.mul_right_comm (2*M) (d*e)] at v
  rw [Int.mul_right_comm (2*M) (n*m)]
  exact roundRate hd he hn hm v

#print axioms roundRate
#print axioms hasSpeed
end Delay.Spline
