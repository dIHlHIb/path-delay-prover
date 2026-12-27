import LineWave
namespace Delay

-- Piecewise quadratic voltages with equal values at adjacent endpoints.
structure Spline where
  f : Nat → Nat → Curve
  joins : ∀ k i, (f k i).c = (f (k+1) i).a

namespace Spline
variable (x : Spline)

def atTime (i : Nat) (t d : Int) :=
  (x.f (t/d).toNat i).eval (d-t%d) (t%d)

theorem localValue (k i : Nat) (d b : Int) (hd : 0 < d) (l : 0 ≤ b) (u : b < d) :
    x.atTime i (k*d+b) d = (x.f k i).eval (d-b) b := by
  have e : ((k:Int)*d+b)/d=k ∧ ((k:Int)*d+b)%d=b :=
    (Int.ediv_emod_unique hd).mpr ⟨by rw [Int.mul_comm,Int.add_comm],l,u⟩
  simp only [atTime,e.1,e.2,show (k:Int).toNat=k by omega]

theorem closed (k i : Nat) (d b : Int) (hd : 0 < d) (l : 0 ≤ b) (u : b ≤ d) :
    x.atTime i (k*d+b) d = (x.f k i).eval (d-b) b := by
  rcases (show d=b ∨ b<d by omega) with rfl|h
  · have e := x.localValue (k+1) i d 0 hd (Int.le_refl _) hd
    simp only [Int.ofNat_succ,Int.add_mul,Int.one_mul,Int.add_zero] at e
    rw [e]
    simp [Curve.eval,x.joins]
  exact x.localValue _ _ _ _ hd l h

theorem locate (t d : Int) (ht : 0 ≤ t) (hd : 0 < d) :
    ∃ (k : Nat) (b : Int), 0 ≤ b ∧ b < d ∧ t = k*d+b := by
  refine ⟨(t/d).toNat,t%d,Int.emod_nonneg _ (Int.ne_of_gt hd),Int.emod_lt_of_pos _ hd,?_⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg ht (Int.le_of_lt hd)),Int.mul_comm,Int.ediv_add_emod]

theorem scale (i : Nat) (t d c : Int) (ht : 0 ≤ t) (hd : 0 < d) (hc : 0 < c) :
    x.atTime i (t*c) (d*c) = c*c*x.atTime i t d := by
  obtain ⟨k,b,l,u,rfl⟩ := locate t d ht hd
  rw [Int.add_mul,Int.mul_assoc (k:Int),x.localValue k i (d*c) (b*c) (Int.mul_pos hd hc)
    (Int.mul_nonneg l (Int.le_of_lt hc)) (Int.mul_lt_mul_of_pos_right u hc),
    x.localValue k i d b hd l u,← Int.sub_mul,Int.mul_comm _ c,Int.mul_comm b c,homogeneous]

theorem consistent (i : Nat) (t d j e : Int) (ht : 0 ≤ t) (hd : 0 < d) (hj : 0 ≤ j)
    (he : 0 < e) (eq : t*e = j*d) :
    x.atTime i t d * (e*e) = x.atTime i j e * (d*d) := by
  rw [Int.mul_comm _ (e*e),Int.mul_comm _ (d*d),← x.scale i t d e ht hd he,
    ← x.scale i j e d hj he hd,eq,Int.mul_comm d e]

def wave : Wave where
  lo i t d n := x.atTime i t d*n/(d*d)
  hi i t d n := -((-x.atTime i t d)*n/(d*d))
  ordered := by
    intro i t d n _ hd _
    rw [Int.neg_mul]
    exact (Sample.floorPair _ _ (Int.mul_pos hd hd)).1
  refineLo := by
    intro i t d n j e c ht hd _ hj he hc eq
    simpa only [Int.one_mul] using Sample.floorRefine 1 _ _ n _ _ _ (Int.mul_pos hd hd)
      (Int.mul_pos he he) hc (x.consistent i t d j e ht hd hj he eq)
  refineHi := by
    intro i t d n j e c ht hd _ hj he hc eq
    have z := Sample.floorRefine (-1) _ _ n _ _ _ (Int.mul_pos hd hd)
      (Int.mul_pos he he) hc (x.consistent i t d j e ht hd hj he eq)
    rw [Int.mul_add,Int.mul_one] at z
    simp only [Int.neg_mul (1:Int),Int.one_mul] at z
    simp only [Int.mul_sub,Int.mul_neg c,Int.mul_one]
    omega
  tight := by
    intro i t d n _ hd _
    rw [Int.neg_mul]
    exact (Sample.floorPair _ _ (Int.mul_pos hd hd)).2

theorem exactValue (k i : Nat) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : 0 < a+b) :
    (x.wave.readings.trace 0 0).floor k i a b = (x.f k i).eval a b ∧
    (x.wave.readings.trace 0 0).ceil k i a b = (x.f k i).eval a b := by
  have e := Int.ne_of_gt (Int.mul_pos p p)
  simp only [Values.trace,Wave.readings,wave,Int.mul_ediv_cancel _ e,
    x.closed k i (a+b) b p hb (by omega),Int.add_sub_cancel,Int.neg_neg,and_self]

#print axioms closed
#print axioms consistent
#print axioms wave
#print axioms exactValue
end Spline
end Delay
