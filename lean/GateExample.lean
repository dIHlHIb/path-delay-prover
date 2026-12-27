import GateRows
namespace Delay.Path.Snapshot.Example

-- First stage, drive stack, at the end of the input ramp.
-- At x=0 and z=1 the output current is 0.2366 mA.
def net : Net :=
  ⟨(9000,11000),#[⟨.nand2,(1000,1000),0,Array.replicate 4 (0,0)⟩],20,true⟩

def bias : Bias := ⟨1,0,0,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

def site : Site net 1 supply ground supply where
  q := bias
  x := 0
  inner := S
  t := fun _ => 350*milli
  ordered := by decide
  output := bias.earth.1
  node := fun _ => bias.power.1
  thresholds := by
    intro j h
    change j < 4 at h
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      unfold Bias.threshold <;> decide +kernel

def rows : RowSystem net where
  A := 1
  C := fun _ => S
  y := fun i => if i=1 then 236600000000 else 0
  H := fun _ => S*236600000000
  pos := by decide
  load := by
    intro i l h
    change i ≤ 1 at h
    have : i=1 := by omega
    subst i; unfold Within; decide +kernel
  law := by
    intro i l h
    change i ≤ 1 at h
    have : i=1 := by omega
    subst i; decide +kernel

def sample : Snapshot rows where
  duration := ⟨10000,1,by decide,by unfold Within; decide⟩
  k := 200
  Z := 1
  a := 1
  b := 0
  gate := fun _ => supply
  output := fun _ => ground
  node := fun _ => supply
  pos := by decide
  left := by decide
  right := by decide
  drive := by decide
  stop := by decide
  rows := by
    intro i l h
    change i ≤ 1 at h
    have : i=1 := by omega
    subst i
    exact ⟨site,rfl,rfl,by decide +kernel⟩

def bands : Pivots :=
  ⟨#[(0,0),(S,S)],#[(0,0),(S,S),(0,0)],#[(0,0),(S,S),(0,0)]⟩

theorem checked : pivots net = some bands := by rw [pivotsEq]; rfl

theorem currents :
    site.total = 236600000000*100*S ∧ site.partner = 0 ∧ site.series = site.total ∧
    1*(site.partner-site.series) ≤ bias.bound (flux net 1 1 supply ground supply 2) ∧
    (-1)*(site.total-site.series+site.partner) ≤ bias.bound (flux net 1 (-1) supply ground supply 3) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,
   site.nodeFlux (by decide) (Or.inr rfl),site.stackFlux (by decide) (Or.inl rfl)⟩

theorem rate :
    1*rows.y 1 ≤ sample.Z*linear sample.a sample.b
      ((sample.sources (Pass.equations checked).1).result bands 1 1) ∧
    (-1)*rows.y 1 ≤ sample.Z*linear sample.a sample.b
      ((sample.sources (Pass.equations checked).1).result bands 1 (-1)) :=
  ⟨sample.voltage checked (by decide) (by decide) (Or.inr rfl),
   sample.voltage checked (by decide) (by decide) (Or.inl rfl)⟩

#print axioms sample
#print axioms currents
#print axioms rate
end Delay.Path.Snapshot.Example
