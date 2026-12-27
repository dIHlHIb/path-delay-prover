import Local
import RampDelay
import PointDelay
namespace Delay.Path.Decoded

theorem checkedRamp {v : Values} {x : Signal}
    (co : Coherent (v.trace 0 0))
    (maj : Majorants inRamp.m (localMargins (slab inRamp) rampRows.rows) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 inRamp.initial)
    (e : Reads x v inRamp.out parts) :
    ∃ f : First x, FirstTouch x f ∧ RealBounds inRamp f 174348957000 241814160000 := by
  obtain ⟨f,_,_,h,_,_,_,b⟩ := localDelay rampTable.1 rampTable.2.2 co maj start e
  obtain ⟨l,r⟩ := Prod.mk.inj rampTimes
  rw [l,r] at b
  exact ⟨f,h,b⟩

theorem checkedPoint {v : Values} {x : Signal}
    (co : Coherent (v.trace 0 0))
    (maj : Majorants point.m (localMargins (slab point) pointRows.rows) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 point.initial)
    (e : Reads x v point.out parts) :
    ∃ f : First x, FirstTouch x f ∧ RealBounds point f 312300150000 312356970000 := by
  obtain ⟨f,_,_,h,_,_,_,b⟩ := localDelay pointTable.1 pointTable.2.2 co maj start e
  obtain ⟨l,r⟩ := Prod.mk.inj pointTimes
  rw [l,r] at b
  exact ⟨f,h,b⟩

#print axioms checkedRamp
#print axioms checkedPoint
end Delay.Path.Decoded
