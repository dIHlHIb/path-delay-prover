import RampTable
import DecodedDelay
namespace Delay.Path.Decoded

theorem rampTimes : (lower inRamp 22012033,upper inRamp 24060472) = (174348957000,241814160000) := by
  decide +kernel

theorem rampDelay {v : Values} {x : Signal}
    (co : Coherent (v.trace 0 0))
    (maj : Majorants inRamp.m (slab inRamp) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 inRamp.initial)
    (e : Reads x v inRamp.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧ Models inRamp (v.trace l h) ∧
      22012033 ≤ l ∧ h ≤ 24060472 ∧ Physical inRamp (v.trace l h) 174348957000 241814160000 := by
  have z := decodedDelay rampTable.1 rampTable.2.2 co maj start e
  obtain ⟨a,b⟩ := Prod.mk.inj rampTimes
  rw [a,b] at z
  exact z

#print axioms rampTimes
#print axioms rampDelay
end Delay.Path.Decoded
