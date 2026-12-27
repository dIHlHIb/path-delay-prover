import RampChunk0
import RampChunk24
import RampChunk48
import RampChunk72
import RampChunk96
import RampChunk120
import RampChunk144
import RampChunk168
import RampChunk192
import RampChunk216
import RampChunk240
namespace Delay.Path.Decoded
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def rampRows : Block inRamp (win inRamp 22012033 24060472) 0 #[(0,0),(0,0)] 241 #[(505252115306,815190967694),(505252115306,815190967694)] :=
  (join (join (join RampChunk0 RampChunk24) (join RampChunk48 (join RampChunk72 RampChunk96))) (join (join RampChunk120 (join RampChunk144 RampChunk168)) (join RampChunk192 (join RampChunk216 RampChunk240))))
theorem rampTable :
    inRamp.valid = true ∧ rampRows.rows.length = 241 ∧
    accepts (slab inRamp) (window inRamp 22012033 24060472) inRamp.initial rampRows.rows = true :=
  ⟨by decide +kernel, rampRows.size, accepted rampRows (by decide +kernel) (by decide) (by decide) (by decide)⟩
#print axioms rampTable
end Delay.Path.Decoded
