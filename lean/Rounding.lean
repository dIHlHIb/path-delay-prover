import Touch
namespace Delay.First
variable {x : Signal} (f : First x)

theorem ordered {a b : Int} (l : f.Lower a) (u : f.Upper b) : a ≤ b := by
  obtain ⟨n,h,w⟩ := l 1 (by decide)
  have := u n h
  apply Int.le_of_lt_add_one
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt h)
  rw [Int.add_mul,Int.one_mul]
  omega

theorem down {a b : Int} (l : f.Lower b) (h : a ≤ b) : f.Lower a := by
  intro e p
  obtain ⟨n,v,g⟩ := l e p
  have z := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt v))
    (Int.le_of_lt p)
  refine ⟨n,v,?_⟩
  rw [Int.mul_sub] at g ⊢
  omega

theorem boundedMax (P : Int → Prop) (a : P 0) (K : Nat) :
    ∃ i : Int, 0 ≤ i ∧ P i ∧ ∀ j, P j → j ≤ K → j ≤ i := by
  induction K with
  | zero => exact ⟨0,by decide,a,by intros; omega⟩
  | succ n ih =>
    by_cases h : P (n+1:Nat)
    · exact ⟨(n+1:Nat),by omega,h,fun _ _ b => b⟩
    obtain ⟨i,w,u,z⟩ := ih
    refine ⟨i,w,u,?_⟩
    intro j p e
    have : j ≠ (n+1:Nat) := fun q => h (q ▸ p)
    exact z j p (by omega)

structure Round (l h : Int) : Prop where
  pos : 0 ≤ l
  order : l ≤ h
  width : h ≤ l+1
  low : ∀ a, a ≤ l ↔ f.Lower a
  high : ∀ a, h ≤ a ↔ f.Upper a

theorem round (v : Finite x) : ∃ l h, f.Round l h := by
  obtain ⟨K,p,h⟩ := v
  have b : f.Upper K := fun n hn =>
    f.least _ _ hn (Int.mul_nonneg p (Int.le_of_lt hn)) (h n hn)
  have z : f.Lower 0 := f.single (by decide : (0:Int)<1) (by have := f.nonneg 1 (by decide); omega)
  obtain ⟨l,a,w,g⟩ := boundedMax _ z K.toNat
  have low (j : Int) : j ≤ l ↔ f.Lower j :=
    ⟨f.down w,fun u => g _ u (by have := f.ordered u b; omega)⟩
  have up (c : Int) (o : f.Upper c) (j : Int) (e : c ≤ j) : f.Upper j :=
    fun n hn => Int.le_trans (o n hn) (Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt hn))
  by_cases u : f.Upper l
  · exact ⟨l,l,⟨a,by omega,by omega,low,fun j => ⟨up l u j,f.ordered w⟩⟩⟩
  have t : f.Upper (l+1) := by
    intro n hn
    apply Int.le_of_not_gt
    intro r
    have := (low (l+1)).mpr (f.single hn (Int.le_of_lt r))
    omega
  refine ⟨l,l+1,⟨a,by omega,by omega,low,?_⟩⟩
  intro j
  refine ⟨up _ t j,?_⟩
  intro hj
  have := f.ordered w hj
  have : l ≠ j := fun e => u (e.symm ▸ hj)
  omega

#print axioms ordered
#print axioms round
end Delay.First
