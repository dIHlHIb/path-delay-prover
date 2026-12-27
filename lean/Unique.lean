import Equation
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {N : Nat} {u v : Track}

theorem sameCurve {F : Flow.Field Nat} {B K : R} {x y : Flow.Path Nat}
    (g : Regular F B K) (a : Approx F 0 1 x 0) (b : Approx F 0 1 y 0)
    (e : x 0=y 0) (t) (p : UnitI t) : x t=y t := by
  let X (n : Nat) := if n%2=0 then x else y
  have init : CauchyAt X 0 := by
    intro ε w
    refine ⟨0,?_⟩
    intro n m _ _ i
    simp only [X]; split <;> split <;> simp only [e,az] <;> exact nn w
  have ap (n) : Approx F 0 1 (X n) (mesh n) := by
    have h : Approx F 0 1 (X n) 0 := by unfold X; split <;> assumption
    intro i a b s z D w
    exact tr (h i a b s z D w) (ml (sub_nonneg s.ord) (add_le_add (refl _) (nn (meshP n))))
  funext i
  apply subEq
  apply absZ
  apply shrink
  intro ε w
  obtain ⟨n,h⟩ := uniform g zero_le_one ap init ε w
  have L := h (2*n) (2*n+1) (by omega) (by omega) t p i
  simpa only [X,if_pos (by omega : 2*n%2=0),if_neg (by omega : ¬(2*n+1)%2=0),zero_add] using L

theorem Equation.unique (a : Equation ok q N u) (b : Equation ok q N v) (k : Nat) (m : k<N)
    (t : R) (h : UnitI t) : u k t=v k t := by
  obtain ⟨C,f⟩ := a.solution.finite
  obtain ⟨D,j⟩ := b.solution.finite
  let A := abs C+abs D
  have pa : 0≤A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have e {r : State} (w : ∀ i, abs (r i) ≤ A) (k : Nat) :
      field ok q k r=auxiliary ok q k A r := by
    have l : limited A r=r := funext fun i => clipId (w i)
    rw [auxiliary,l]
  have step (k : Nat) (m : k<N) (init : u k 0=v k 0) (t) (h : UnitI t) : u k t=v k t := by
    obtain ⟨B,K,g⟩ := bounded ok q k pa
    exact sameCurve g
      (changeField (fun t w => e (fun i => tr (f _ m t w i)
        (tr (mag C) (plusR _ (abs_nonneg D)))) _) (a.solution.equation _ m))
      (changeField (fun t w => e (fun i => tr (j _ m t w i)
        (tr (mag D) (plusL _ (abs_nonneg C)))) _) (b.solution.equation _ m))
      init t h
  induction k generalizing t with
  | zero => exact step _ m (by rw [a.start,b.start]) t h
  | succ k ih =>
    exact step _ m (by rw [← a.join,← b.join]; exact ih (by omega) 1 ⟨zero_le_one,refl _⟩) t h

#print axioms Equation.unique
end Delay.Path.Circuit
