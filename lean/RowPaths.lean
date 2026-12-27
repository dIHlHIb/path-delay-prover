import RowSystem
namespace Delay.Path.RowSystem
open Message
variable {p : Net} {d : Pivots} (q : RowSystem p)

theorem positive (ok : p.valid = true) (i : Nat) (a : 1 ≤ i) : 0 ≤ p.link i*q.A :=
  Int.mul_nonneg (links ok i a) (Int.le_of_lt q.pos)

theorem frontStep (ok : pivots p = some d) (i : Nat) (h : i < p.n)
    (prior : 0 < i → (q.front i).controls q.A d.left[i]!) :
    Correction q.A (p.link (i+1)) (q.front i) (p.cap (i+1)) d.left[i+1]! := by
  obtain ⟨v,len,l,_⟩ := Pass.equations ok
  have e := l (i+1) (by omega) (by omega)
  by_cases z : i=0
  · subst i
    have m := loads v 1 (by decide) (by omega)
    exact .known rfl (Option.some.inj e) m.2.1 m.2.2.1
  rw [if_neg (by simp [z]),Nat.add_sub_cancel] at e
  exact .pivot _ (fun _ => (prior (by omega)).2.2) e

theorem frontPath (ok : pivots p = some d) (i : Nat) (h : i ≤ p.n) :
    Route (q.front i) (p.link (i+1)*q.A) (q.y i) (q.y (i+1)) ∧
    (0 < i → (q.front i).controls q.A d.left[i]!) := by
  have v := (Pass.equations ok).1
  induction i with
  | zero => exact ⟨.start _ _ _ (q.positive v 1 (by decide)),by intros; omega⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨pc,g,_⟩ := along a
    rw [front]
    exact ⟨.extend a (q.positive v _ (by omega)) (q.dom v (by omega) h)
        (q.law (i+1) (by omega) h),
      fun _ => firstCorrection q.pos (pivot g pc) g.1 (q.load _ (by omega) h)
        (q.frontStep ok i h b)⟩

theorem neighbor (j : Nat)
    (prior : 0 < j → (q.back j).controls q.A d.right[p.n-j+1]!) :
    p.link (p.n-j+1) ≠ 0 →
      Within d.right[p.n-j+1]! (q.back j).d (q.A*(q.back j).w) := by
  intro nz
  by_cases z : j=0
  · subst j
    exact False.elim (nz (lastLink p))
  exact (prior (by omega)).2.2

theorem backPath (ok : pivots p = some d) (j : Nat) (h : j ≤ p.n) :
    Route (q.back j) (p.link (p.n-j+1)*q.A) (q.y (p.n-j+1)) (q.y (p.n-j)) ∧
    (0 < j → (q.back j).controls q.A d.right[p.n-j+1]!) := by
  obtain ⟨v,_,_,_,_,g⟩ := Pass.equations ok
  induction j with
  | zero => exact ⟨.start _ _ _ (q.positive v _ (by omega)),by intros; omega⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨pc,good,_⟩ := along a
    have dom := q.dom v (show 1 ≤ p.n-j by omega) (by omega)
    have law := q.law (p.n-j) (by omega) (by omega)
    have eq := (g (p.n-j) (by omega) (by omega)).1
    have corr : Correction q.A (p.link (p.n-j+1)) (q.back j) (p.cap (p.n-j)) d.right[p.n-j]! :=
      .pivot _ (q.neighbor j b) eq
    rw [back,show p.n-(j+1)+1=p.n-j by omega,show p.n-(j+1)=p.n-j-1 by omega]
    exact ⟨.extend a (q.positive v _ (by omega)) (by omega) (by omega),
      fun _ => firstCorrection q.pos (pivot good pc) good.1 (q.load _ (by omega) (by omega)) corr⟩

#print axioms frontPath
#print axioms backPath
end Delay.Path.RowSystem
