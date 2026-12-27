import Std
namespace GridChoice

-- Extract one subsequence for countably many bounded integer observations.
def Often (p : Nat → Prop) := ∀ b, ∃ n, b ≤ n ∧ p n

theorem pigeon (p : Nat → Prop) (hp : Often p) (f : Nat → Nat)
    (b : Nat) (hb : ∀ n, p n → f n ≤ b) :
    ∃ a, Often (fun n => p n ∧ f n = a) := by
  induction b generalizing p with
  | zero =>
    exact ⟨0,fun k => by
      obtain ⟨n,h,g⟩ := hp k
      exact ⟨n,h,g,Nat.eq_zero_of_le_zero (hb n g)⟩⟩
  | succ b ih =>
    by_cases h : Often (fun n => p n ∧ f n = b+1)
    · exact ⟨_,h⟩
    unfold Often at h
    replace h := Classical.not_forall.mp h
    obtain ⟨s,hs⟩ := h
    have g : Often (fun n => p n ∧ s ≤ n) := by
      intro k
      obtain ⟨n,h,g⟩ := hp (max k s)
      exact ⟨n,by omega,g,by omega⟩
    obtain ⟨a,ha⟩ := ih _ g (by
      intro n hn
      have := hb n hn.1
      have hne : f n ≠ b+1 := fun he => hs ⟨n,hn.2,hn.1,he⟩
      omega)
    refine ⟨a,fun k => ?_⟩
    obtain ⟨n,h,hg,e⟩ := ha k
    exact ⟨n,h,hg.1,e⟩

structure Pool where
  pred : Nat → Prop
  often : Often pred

noncomputable def Pool.refineBy (s : Pool) (f : Nat → Nat) (b : Nat) (hb : ∀ n, f n ≤ b) :
    Pool :=
  let h := pigeon s.pred s.often f b (fun n _ => hb n)
  ⟨fun n => s.pred n ∧ f n = Classical.choose h,Classical.choose_spec h⟩

theorem Pool.inside (s : Pool) (f : Nat → Nat) (b : Nat) (hb : ∀ n, f n ≤ b)
    (n : Nat) (h : (s.refineBy f b hb).pred n) : s.pred n := h.1

theorem Pool.equal (s : Pool) (f : Nat → Nat) (b : Nat) (hb : ∀ n, f n ≤ b)
    {n m : Nat} (h : (s.refineBy f b hb).pred n) (g : (s.refineBy f b hb).pred m) :
    f n = f m := h.2.trans g.2.symm

variable (f : Nat → Nat → Nat) (b : Nat → Nat) (hb : ∀ j n, f j n ≤ b j)
noncomputable def pools : Nat → Pool
  | 0 => ⟨fun _ => True, fun k => ⟨k,Nat.le_refl _,trivial⟩⟩
  | j+1 => (pools j).refineBy (f j) (b j) (hb j)

theorem nest {j k n : Nat} (le : j ≤ k) (h : (pools f b hb k).pred n) :
    (pools f b hb j).pred n := by
  induction k with
  | zero => have : j = 0 := by omega
            subst j; exact h
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; exact h
    exact ih (by omega) (Pool.inside (pools f b hb k) _ _ (hb k) n h)

include b hb in
theorem diagonal : ∃ u : Nat → Nat, (∀ n, n ≤ u n) ∧
    ∀ j n m, j < n → j < m → f j (u n) = f j (u m) := by
  let h := fun n => (pools f b hb n).often n
  let u := fun n => Classical.choose (h n)
  refine ⟨u,fun n => (Classical.choose_spec (h n)).1,?_⟩
  intro j n m hn hm
  have a := nest f b hb hn (Classical.choose_spec (h n)).2
  have c := nest f b hb hm (Classical.choose_spec (h m)).2
  exact Pool.equal (pools f b hb j) _ _ (hb j) a c

#print axioms diagonal
end GridChoice
