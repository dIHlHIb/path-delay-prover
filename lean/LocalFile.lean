import Local
namespace Delay.Path

theorem acceptedFile {p : Net} {a b : Int} {data : String} {v : Values} {x : Signal}
    (ok : check p a b data = true) (co : Coherent (v.trace 0 0))
    (maj : ∀ bs, readRows p.initial data false = some bs →
      Majorants p.m (localMargins (slab p) bs) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 p.initial)
    (e : Reads x v p.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧
      a ≤ l ∧ h ≤ b ∧ RealBounds p f (lower p a) (upper p b) := by
  obtain ⟨valid,pass⟩ := (Bool.and_eq_true _ _).mp ok
  unfold validate at pass
  split at pass
  · contradiction
  rename_i rows hr
  exact localDelay valid pass co (maj rows hr) start e

#print axioms acceptedFile
end Delay.Path
