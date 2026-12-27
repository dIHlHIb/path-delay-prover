import CenterProof
namespace Delay.Path.Decoded
open Spline
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem rampInput : HasExample inRamp rampRows.rows :=
  interpolate rampTable.2.2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rampExample :
    ∃ (v : Wave) (s : v.Speed inRamp.out) (f : First (s.signal parts (by decide))),
      Majorants inRamp.m (localMargins (slab inRamp) rampRows.rows) (v.readings.trace 0 0) ∧
      AtKnot (v.readings.trace 0 0) 0 inRamp.initial ∧ FirstTouch _ f ∧
      RealBounds inRamp f 174348957000 241814160000 := by
  obtain ⟨v,⟨s⟩,maj,init⟩ := rampInput
  obtain ⟨f,hit,bounds⟩ := waveRamp s maj init
  exact ⟨v,s,f,maj,init,hit,bounds⟩

#print axioms rampInput
#print axioms rampExample
end Delay.Path.Decoded
