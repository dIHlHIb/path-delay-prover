import GridFunctions
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow
variable {s t : Nat → R} {a b : R}

theorem limC (x : R) : Lim (fun _ => x) x :=
  fun _ p => ⟨0,fun _ _ => by rw [az]; exact p⟩
theorem limSub (h : Lim s a) (k : Lim t b) : Lim (fun n => s n-t n) (a-b) := by
  have z := h.add (k.smul (-1))
  simpa only [neg_mul,one_mul,sub_eq] using z

theorem limCau (h : Lim s a) : Cau s := by
  intro ε p
  obtain ⟨d,q,e⟩ := exists_half p
  obtain ⟨N,g⟩ := h d q
  refine ⟨N,?_⟩
  intro i j f w
  have z := abs_add (s i-a) (a-s j)
  rw [show s i-a+(a-s j)=s i-s j by cring,abs_sub_comm a] at z
  rw [← e]
  exact lt_of_le_of_lt z (add_lt_add (g i f) (nn (g j w)))

theorem limMul (h : Lim s a) (k : Lim t b) : Lim (fun n => s n*t n) (a*b) := by
  obtain ⟨_,_,q⟩ := (limCau k).bdd
  have v := limSub h (limC a)
  rw [subSelf] at v
  have w := (Lim.mul_bdd v q).add (k.smul a)
  rw [zero_add] at w
  have e : (fun n => (s n-a)*t n+a*t n)=(fun n => s n*t n) := by funext n; cring
  rwa [e] at w

theorem limLe (h : Lim s a) (k : Lim t b) (w : ∀ n, s n ≤ t n) : a ≤ b := by
  apply shrink
  intro ε p
  obtain ⟨d,q,e⟩ := exists_half p
  obtain ⟨A,L⟩ := h d q
  obtain ⟨B,H⟩ := k d q
  have m := tr (magN _) (nn (L (A+B) (by omega)))
  have v := tr (mag _) (nn (H (A+B) (by omega)))
  rw [← e]
  exact lin2 (add_le_add m v) (w (A+B)) (by cring)

theorem limPos (h : Lim s a) : Lim (fun n => pos (s n)) (pos a) := by
  intro ε p
  obtain ⟨d,q,e⟩ := exists_half p
  obtain ⟨N,z⟩ := h d q
  refine ⟨N,fun n f => lt_of_le_of_lt (nonexp (nn (z n f))) ?_⟩
  rw [← e]; exact ltadd d q

theorem floorExists (x : R) : ∃ i : Int, Z i ≤ x ∧ x < Z i + 1 := by
  obtain ⟨L,l⟩ := arch (-x)
  obtain ⟨U,u⟩ := arch x
  have left : Z (-(L:Int)) ≤ x := by rw [ZN,natZ]; exact lin l (by cring)
  have m (n : Nat) : ∃ i : Int, Z i ≤ x ∧ (x < Z i+1 ∨ i= -(L:Int)+n) := by
    induction n with
    | zero => exact ⟨_,left,.inr (by omega)⟩
    | succ n ih =>
      obtain ⟨i,a,b⟩ := ih
      by_cases t : x < Z i+1
      · exact ⟨i,a,.inl t⟩
      exact ⟨i+1,by rw [ZA,Z1]; exact not_lt.mp t,.inr (by have := b.resolve_left t; omega)⟩
  obtain ⟨i,a,b⟩ := m (L+U)
  refine ⟨i,a,b.elim id ?_⟩
  intro w
  rw [show i=(U:Int) by omega,natZ]
  exact lt_of_le_of_lt u (ltadd _ zero_lt_one)
def floor (x : R) := (floorExists x).choose
theorem floorSpec (x : R) : Z (floor x) ≤ x ∧ x < Z (floor x)+1 := (floorExists x).choose_spec

theorem floorMax {x : R} {i : Int} (h : Z i ≤ x) : i ≤ floor x := by
  by_cases a : i ≤ floor x
  · exact a
  have g := zle (show floor x+1 ≤ i by omega)
  rw [ZA,Z1] at g
  exact absurd (tr g h) (floorSpec x).2

def den (n : Nat) : Int := n+1
theorem denP (n : Nat) : 0 < den n := by unfold den; omega
def digit (x : R) (n : Nat) := floor (Z (den n)*x)
def sample (x : R) (n : Nat) := Z (digit x n)*mesh n
theorem meshE (n : Nat) : Z (den n)*mesh n=1 := by
  rw [show den n=((n+1:Nat):Int) by unfold den; omega,natZ]
  exact invE (nc_pos (Nat.succ_pos n))
theorem digitRange (h : In 0 1 a) (n : Nat) : 0 ≤ digit a n ∧ digit a n ≤ den n := by
  have v := znn (Int.le_of_lt (denP n))
  refine ⟨floorMax (by rw [Z0]; exact mn v h.1),ofZ (tr (floorSpec _).1 ?_)⟩
  exact tr (ml v h.2) (eqle (mul_one _))

theorem digits (x : R) : Lim (sample x) x := by
  intro ε p
  obtain ⟨d,q,e⟩ := exists_half p
  obtain ⟨N,z⟩ := fine q
  refine ⟨N,?_⟩
  intro n hn
  have w := nn (meshP n)
  obtain ⟨a,b⟩ := floorSpec (Z (den n)*x)
  have L := mr a w
  have U := mr (nn b) w
  have E : Z (den n)*x*mesh n=x := lc (meshE n) x (by cring)
  rw [E] at L U
  refine lt_of_le_of_lt (tr (bound ?_ ?_) (z n hn)) ?_
  · exact lin2 L w (by unfold sample digit; cring)
  · exact lin U (by unfold sample digit; cring)
  rw [← e]; exact ltadd _ q

#print axioms digits
#print axioms limLe
end Flow
