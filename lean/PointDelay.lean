import PointTable
import DecodedDelay
namespace Delay.Path.Decoded

theorem pointTimes : (lower point 41230015,upper point 41235697) = (312300150000,312356970000) := by
  decide +kernel

theorem pointDelay {v : Values} {x : Signal}
    (co : Coherent (v.trace 0 0))
    (maj : Majorants point.m (slab point) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 point.initial)
    (e : Reads x v point.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧ Models point (v.trace l h) ∧
      41230015 ≤ l ∧ h ≤ 41235697 ∧ Physical point (v.trace l h) 312300150000 312356970000 := by
  have z := decodedDelay pointTable.1 pointTable.2.2 co maj start e
  obtain ⟨a,b⟩ := Prod.mk.inj pointTimes
  rw [a,b] at z
  exact z

#print axioms pointTimes
#print axioms pointDelay
end Delay.Path.Decoded
