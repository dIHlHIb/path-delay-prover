import Moving
import ExampleFirst
namespace Delay.Sample

theorem scaleLine (k i : Nat) (a b c : Int) :
    line k i (c*a) (c*b) = c*c*line k i a b := homogeneous _ _ _ _

theorem coherent : Coherent signal := by
  intro k i a b s _ _ _ sign c pc
  have p := Int.mul_pos pc pc
  rcases sign with rfl|rfl <;> simp [sideVal,signal,scaleLine,Int.mul_sub,Int.mul_neg] <;> omega

theorem delta (k i : Nat) (a b : Int) :
    line k i (a-1) (b+1)-line k i a b = D*(a+b) := by
  rw [← linearExact,← linearExact,show a-1+(b+1)=a+b by omega]
  unfold linear; dsimp
  rw [show k*(a+b)+(b+1)=(k*(a+b)+b)+1 by omega,Int.mul_add D _ 1,Int.mul_one,Int.add_mul]
  omega

theorem slopes : Majorants 1 margins signal := by
  refine ⟨by decide,?_⟩
  intro k w es _ e
  unfold margins at e
  split at e
  case isFalse => contradiction
  rename_i size
  injection e with e
  subst es
  refine ⟨1,by decide,?_⟩
  intro a b ha hb _ z i hi s hs
  have zero : i = 0 := by omega
  subst i
  have bound := z 0 hi s hs
  have p := Int.mul_nonneg (show 0 ≤ a+b by omega) (show 0 ≤ a+b by omega)
  have d := delta k 0 a b
  rcases hs with rfl|rfl
  · refine ⟨(-D,-D),?_,?_⟩
    · simp [Box.side,getElem!_pos w 0 hi]
    have l : 2*(-line k 0 (a-1) (b+1) - -line k 0 a b) = slope a b (-D,-D) := by
      simp only [slope,Int.mul_neg,Int.mul_add,Int.add_mul,Int.sub_mul,Int.one_mul,
        Int.mul_assoc,Int.mul_comm a D,Int.mul_comm b D] at d ⊢
      omega
    simp only [signal,sideVal,show ¬(0:Int)< -1 by decide,↓reduceIte,Int.mul_one,Int.one_mul,l,
      Int.mul_add (a+b)] at bound p ⊢
    omega
  refine ⟨(D,D),?_,?_⟩
  · simp [Box.side,getElem!_pos w 0 hi]
  have l : 2*(line k 0 (a-1) (b+1) - line k 0 a b) = slope a b (D,D) := by
    simp only [slope,Int.mul_add,Int.add_mul,Int.sub_mul,Int.one_mul,
      Int.mul_assoc,Int.mul_comm a D,Int.mul_comm b D] at d ⊢
    omega
  simp only [signal,sideVal,show (0:Int)<1 by decide,↓reduceIte,Int.mul_one,Int.one_mul,l,
    Int.mul_add (a+b)] at bound p ⊢
  omega

theorem movingExample :
    ∃ (f : First rampSignal) (l h : Int), FirstTouch rampSignal f ∧ f.Round l h ∧
      4 ≤ l ∧ h ≤ 6 := by
  have c := coherent
  have q := slopes
  have s := start
  rw [← old] at c q s
  exact enclosing (w := early) (v := linear) accepted c q s reads

#print axioms coherent
#print axioms slopes
#print axioms movingExample
end Delay.Sample
