import Separation
namespace Delay
def Finite (x : Signal) := ∃ U : Int, 0 ≤ U ∧ ∀ n, 0 < n → x.touch n (U*n)

structure First (x : Signal) where
  atGrid : Int → Int
  nonneg : ∀ n, 0 < n → 0 ≤ atGrid n
  close : ∀ n, 0 < n → x.touch n (atGrid n)
  least : ∀ n j, 0 < n → 0 ≤ j → x.touch n j → atGrid n ≤ j

variable {x : Signal}

theorem firstExists (h : Finite x) : Nonempty (First x) := by
  obtain ⟨U,a,b⟩ := h
  have p (n : Int) (hn : 0 < n) :=
    x.earliest (Int.mul_nonneg a (Int.le_of_lt hn)) (b n hn)
  let v := fun n => if h : 0 < n then Classical.choose (p n h) else 0
  refine ⟨⟨v,?_,?_,?_⟩⟩
  · intro n hn
    unfold v; rw [dif_pos hn]
    exact (Classical.choose_spec (p n hn)).1
  · intro n hn
    unfold v; rw [dif_pos hn]
    exact (Classical.choose_spec (p n hn)).2.2.1
  intro n j hn hj z
  unfold v; rw [dif_pos hn]
  exact (Classical.choose_spec (p n hn)).2.2.2 j hj z

namespace First
variable (f : First x)

theorem contact (n : Int) (p : 0 < n) :
    -(2*x.B) ≤ x.val n (f.atGrid n)-n*half ∧ x.val n (f.atGrid n)-n*half ≤ 0 := by
  have z := f.close n p
  have a := f.nonneg n p
  have := x.pos
  unfold Signal.touch at z
  refine ⟨by omega,?_⟩
  by_cases h : f.atGrid n = 0
  · rw [h,x.zero n p]
    unfold half S; omega
  let j := f.atGrid n-1
  have b : 0 ≤ j := by unfold j; omega
  have l : ¬ x.touch n j := fun e => by have := f.least n j p b e; unfold j at *; omega
  have d := (x.step n j p b).2
  rw [show j+1=f.atGrid n by unfold j; omega] at d
  unfold Signal.touch at l
  omega

theorem earlier {n m j : Int} (p : 0 < n) (h : 2*n ≤ m) (a : 0 ≤ j)
    (e : x.touch m j) : f.atGrid n*m ≤ j*n := by
  have pm : 0 < m := by omega
  let t := j*n/m
  have u : 0 ≤ t := Int.ediv_nonneg (Int.mul_nonneg a (Int.le_of_lt p)) (Int.le_of_lt pm)
  have b : t*m ≤ j*n ∧ j*n < (t+1)*m := by
    have := Int.emod_add_ediv (j*n) m
    have := Int.emod_nonneg (j*n) (Int.ne_of_gt pm)
    have := Int.emod_lt_of_pos (j*n) pm
    unfold t
    rw [Int.add_mul,Int.one_mul,Int.mul_comm _ m]
    omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (f.least _ t p u
    (x.before p h u a b.1 b.2 e)) (Int.le_of_lt pm)) b.1

theorem later {n m : Int} (p : 0 < n) (h : 2*n ≤ m) : f.atGrid n*m ≤ f.atGrid m*n :=
  f.earlier p h (f.nonneg m (by omega)) (f.close m (by omega))

-- Lower and upper comparisons against the supremum of atGrid n / n.
def Lower (a : Int) := ∀ e : Int, 0 < e → ∃ n, 0 < n ∧ e*(a*n-f.atGrid n) < n
def Upper (a : Int) := ∀ n, 0 < n → f.atGrid n ≤ a*n

theorem single {a n : Int} (p : 0 < n) (h : a*n ≤ f.atGrid n) : f.Lower a := by
  intro e he
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt he) (show a*n-f.atGrid n ≤ 0 by omega)
  exact ⟨n,p,by omega⟩

theorem arbitrarily {a : Int} (l : f.Lower a) (e : Int) (he : 0 < e) (K : Int) :
    ∃ m, K < m ∧ 0 < m ∧ e*(a*m-f.atGrid m) < m := by
  obtain ⟨n,h,b⟩ := l e he
  let m := 2*n+max 0 K+1
  have w : 2*n ≤ m := by unfold m; omega
  have p : 0 < m := by omega
  have r := Int.mul_lt_mul_of_pos_right b p
  have z := Int.mul_le_mul_of_nonneg_left (f.later h w) (Int.le_of_lt he)
  rw [Int.mul_assoc,Int.sub_mul,Int.mul_right_comm a n m,Int.mul_comm n m,Int.mul_sub] at r
  refine ⟨m,by unfold m; omega,p,?_⟩
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt h)
  rw [Int.mul_assoc,Int.sub_mul,Int.mul_sub]
  omega

#print axioms contact
#print axioms earlier
#print axioms later
#print axioms arbitrarily
end First
#print axioms firstExists
end Delay
