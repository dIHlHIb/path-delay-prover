import RealMargins
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {u : Track} {N k : Nat} {A r : R}
    {rows : List Slab} {raw : Slab} {w : Window} {t : Trace} {prev : Ends}

theorem trapRows {M : Margins} (ode : ODEstep M t) (join : Joined t)
    (start : AtKnot t k prev) (acc : replay M w rows k prev=true)
    (n : Nat) (m : n<rows.length) :
    Tube t (k+n) rows[n] ∧ rows[n].all Box.ordered=true ∧ ∃ es, M (k+n) rows[n]=some es := by
  induction rows generalizing k prev n with
  | nil => contradiction
  | cons b bs ih =>
    rw [replay] at acc
    split at acc
    · rename_i pass
      have e := ((Bool.and_eq_true _ _).mp pass).1
      obtain ⟨a,x⟩ := step_sound ode join start e
      cases n with
      | zero =>
        simp only [step,Bool.and_eq_true] at e
        refine ⟨a,e.1.2,?_⟩
        cases eq : M k b with
        | none => rw [eq] at e; simp at e
        | some es => exact ⟨es,eq⟩
      | succ n =>
        rw [show k+n.succ=k+1+n by omega]
        exact ih x acc n (by simpa using m)
    contradiction

theorem tubeFits (h : Trial ok q N u A) (hk : k<N)
    (z : Tube (trace q u) k raw) (a : UnitI r) : Fits q raw r (u k r) := by
  have e n : ratio (digit r n) (opposite r n+digit r n)=sample r n := by
    apply Fld.cancel (ne_of_gt (zp (weightsP r n)))
    rw [ratioE _ (weightsP r n),digitE]
  apply fitLimit h hk _ a (digits r)
  · intro n
    rw [← e]
    apply insideFits h.toJoinedRun (leftP a n) (digitRange a n).1 (weightsP r n)
    intro j m s sg
    obtain ⟨x,y⟩ := z j m _ _ (leftP a n) (digitRange a n).1 (weightsP r n)
    rcases sg with rfl|rfl <;> simp [sideVal,Box.side] <;> omega
  intro n
  rw [← e,complement]; exact ratioI (denP n) (digitRange a n).1 (digitRange a n).2

theorem Trial.trapped (h : Trial ok q rows.length u A)
    (pass : accepts (slab p) w p.initial rows=true) (hk : k<rows.length) (a : UnitI r) :
    Fits q rows[k] r (u k r) ∧ (∀ j, abs (u k r j)≤V+V) ∧
      auxiliary ok q k A (u k r)=field ok q k (u k r) := by
  have z := localAccept pass
  simp only [accepts,Bool.and_eq_true] at z
  obtain ⟨b,l,es,t⟩ := trapRows (faces (wave q u).coherent h.major) (joined _ _ _)
    (knotRead h.toJoinedRun q) z.2 k hk
  rw [Nat.zero_add] at b t
  unfold localMargins at t
  split at t
  · obtain ⟨d,pr,po,c⟩ := checked l t
    have v := tubeFits h hk b a
    exact ⟨v,c.boundedState h hk a v,c.unclipped h hk a v⟩
  contradiction

theorem Trial.solve (h : Trial ok q rows.length u A)
    (pass : accepts (slab p) w p.initial rows=true) : Solution ok q rows.length u :=
  ⟨h.toJoinedRun,⟨V+V,fun _ hk _ a => (h.trapped pass hk a).2.1⟩,
    fun k hk => changeField (fun _ a => (h.trapped pass hk a).2.2) (h.eqn k hk)⟩

theorem existsSolution (ok : p.valid=true) (q : Params p)
    (pass : accepts (slab p) w p.initial rows=true) : ∃ u, Solution ok q rows.length u := by
  obtain ⟨u,h⟩ := extend ok q rows.length
  exact ⟨u,h.solve pass⟩

theorem enclosure (h : Solution ok q rows.length u)
    (pass : accepts (slab p) w p.initial rows=true) (hk : k<rows.length) (a : UnitI r) :
    Fits q rows[k] r (u k r) ∧ ∀ j, abs (u k r j)≤V+V := by
  obtain ⟨_,g⟩ := trialOfSolution h
  have z := g.trapped pass hk a
  exact ⟨z.1,z.2.1⟩

#print axioms Trial.trapped
#print axioms existsSolution
#print axioms enclosure
end Delay.Path.Circuit
