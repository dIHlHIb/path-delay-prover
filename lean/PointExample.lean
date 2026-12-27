import CenterProof
namespace Delay.Path.Decoded
open Spline
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem pointInput : HasExample point pointRows.rows :=
  interpolate pointTable.2.2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pointExample :
    ∃ (v : Wave) (s : v.Speed point.out) (f : First (s.signal parts (by decide))),
      Majorants point.m (localMargins (slab point) pointRows.rows) (v.readings.trace 0 0) ∧
      AtKnot (v.readings.trace 0 0) 0 point.initial ∧ FirstTouch _ f ∧
      RealBounds point f 312300150000 312356970000 := by
  obtain ⟨v,⟨s⟩,maj,init⟩ := pointInput
  obtain ⟨f,hit,bounds⟩ := wavePoint s maj init
  exact ⟨v,s,f,maj,init,hit,bounds⟩

#print axioms pointInput
#print axioms pointExample
end Delay.Path.Decoded
