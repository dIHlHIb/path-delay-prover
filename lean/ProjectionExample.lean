import Tighten
namespace Delay.Path.Position
def net : Net :=
  let g := (⟨Kind.inv,(975,1025),80,#[(-30,30),(-30,30)]⟩ : Gate)
  ⟨(9000,11000),#[g,⟨.nor2,(975,1025),80,Array.replicate 4 (-30,30)⟩,g],20,true⟩

def cells : Array Bands :=
  let x := fixed (flat half)
  #[{}, {x := x}, ⟨x,fixed (flat 580000000000),fixed (flat 600000000000),
    fixed (flat 480000000000)⟩, {x := x}, {}]

-- The load, both links, the three voltages and both charge readings
-- satisfy the row and tighten tests simultaneously.
theorem tightenedExample :
    net.valid = true ∧ (tighten net cells 2).ordered = true ∧
    exampleRow.holds (tighten net cells 2) exampleRow.x := by
  refine ⟨by decide +kernel,tightenedOrder net cells 2 (by decide),?_⟩
  apply exampleRow.tightened
  · decide
  · decide
  · rfl
  · unfold holds Band; decide
  · unfold holds Band; decide
  · unfold holds Band; decide
  intro _
  unfold holds Band
  decide

#print axioms tightenedExample
end Delay.Path.Position
