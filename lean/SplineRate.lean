import Spline
namespace Delay.Spline

theorem finiteMax (a : Nat → Int) (n : Nat) :
    ∃ m : Int, 0 ≤ m ∧ ∀ j, j < n → a j ≤ m := by
  induction n with
  | zero => exact ⟨0,by decide,by intros; omega⟩
  | succ n ih =>
    obtain ⟨m,p,h⟩ := ih
    refine ⟨max m (a n),by omega,?_⟩
    intro j l
    by_cases e : j=n
    · subst j; omega
    have := h j (by omega)
    omega

def limits (y : Curve) (M : Int) :=
  -(M) ≤ y.b-y.a ∧ y.b-y.a ≤ M ∧ -(M) ≤ y.c-y.b ∧ y.c-y.b ≤ M

variable (x : Spline) (i : Nat)

theorem bounded (N : Nat) (tail : ∀ k, N ≤ k → ∃ v, x.f k i = flat v) :
    ∃ M, 0 ≤ M ∧ ∀ k, limits (x.f k i) M := by
  obtain ⟨M,p,h⟩ := finiteMax (fun k =>
    absI ((x.f k i).b-(x.f k i).a)+absI ((x.f k i).c-(x.f k i).b)) N
  refine ⟨M,p,?_⟩
  intro k
  by_cases e : N ≤ k
  · obtain ⟨v,f⟩ := tail k e
    rw [f]
    simp only [limits,flat]; omega
  have z := h k (by omega)
  unfold limits absI at *
  omega

variable {x i} {M : Int}

theorem change (h : ∀ k, limits (x.f k i) M) (t d : Int) (ht : 0 ≤ t) (hd : 0 < d) :
    -(2*M*d) ≤ x.atTime i (t+1) d - x.atTime i t d ∧
    x.atTime i (t+1) d - x.atTime i t d ≤ 2*M*d := by
  obtain ⟨k,b,l,u,rfl⟩ := locate t d ht hd
  rw [Int.add_assoc,x.closed k i d (b+1) hd (by omega) (by omega),
      x.localValue k i d b hd l u,show d-(b+1)=d-b-1 by omega,midpoint]
  let y := x.f k i
  obtain ⟨a,c,e,f⟩ := h k
  have p : 0 ≤ 2*(d-b)-1 := by omega
  have q : 0 ≤ 2*b+1 := by omega
  have v := Int.mul_le_mul_of_nonneg_left a p
  have w := Int.mul_le_mul_of_nonneg_left c p
  have j := Int.mul_le_mul_of_nonneg_left e q
  have r := Int.mul_le_mul_of_nonneg_left f q
  have eq : (2*(d-b)-1)*M+(2*b+1)*M = 2*M*d := by
    rw [← Int.add_mul, show 2*(d-b)-1+(2*b+1)=2*d by omega]; ac_rfl
  simp only [slope,Int.mul_neg] at *
  omega

theorem distance (h : ∀ k, limits (x.f k i) M) (d t : Int) (hd : 0 < d) (ht : 0 ≤ t)
    (j : Nat) :
    -(2*M*d*j) ≤ x.atTime i (t+j) d-x.atTime i t d ∧
    x.atTime i (t+j) d-x.atTime i t d ≤ 2*M*d*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := change h (t+j) d (by omega) hd
    rw [Int.ofNat_succ,Int.mul_add,Int.mul_one,← Int.add_assoc]
    omega

theorem velocity (h : ∀ k, limits (x.f k i) M) (t d j e : Int)
    (ht : 0 ≤ t) (hd : 0 < d) (hj : 0 ≤ j) (he : 0 < e) :
    e*e*x.atTime i t d-d*d*x.atTime i j e ≤ 2*M*(d*e)*absI (t*e-j*d) := by
  rw [← x.scale _ _ _ _ ht hd he,← x.scale _ _ _ _ hj he hd,Int.mul_comm e d]
  by_cases l : j*d ≤ t*e
  · have a := (distance h (d*e) (j*d) (Int.mul_pos hd he)
      (Int.mul_nonneg hj (Int.le_of_lt hd)) (t*e-j*d).toNat).2
    rw [show j*d+((t*e-j*d).toNat:Int)=t*e by omega,
      show ((t*e-j*d).toNat:Int) = absI (t*e-j*d) by unfold absI; omega] at a
    exact a
  have a := (distance h (d*e) (t*e) (Int.mul_pos hd he)
    (Int.mul_nonneg ht (Int.le_of_lt he)) (j*d-t*e).toNat).1
  rw [show t*e+((j*d-t*e).toNat:Int)=j*d by omega,
    show ((j*d-t*e).toNat:Int) = absI (t*e-j*d) by unfold absI; omega] at a
  omega

#print axioms bounded
#print axioms change
#print axioms velocity
end Delay.Spline
