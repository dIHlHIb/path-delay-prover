import CircuitDelay
import RampDelay
import PointDelay
noncomputable section
namespace Delay.Path.Decoded
open Circuit

theorem rampCircuit (q : Params inRamp) :
    Guarantee rampTable.1 q 241 22012033 24060472 174348957000 241814160000 := by
  have v := fromTable rampTable.1 rampTable.2.2 q
  obtain ⟨l,h⟩ := Prod.mk.inj rampTimes
  simp only [rampTable.2.1,l,h] at v
  exact v

theorem pointCircuit (q : Params point) :
    Guarantee pointTable.1 q 413 41230015 41235697 312300150000 312356970000 := by
  have v := fromTable pointTable.1 pointTable.2.2 q
  obtain ⟨l,h⟩ := Prod.mk.inj pointTimes
  simp only [pointTable.2.1,l,h] at v
  exact v

theorem rampRun :
    ∃ u, Equation rampTable.1 (lowVector rampTable.1) 241 u ∧
      Outcome (lowVector rampTable.1) 241 u 22012033 24060472 174348957000 241814160000 := by
  obtain ⟨⟨u,v⟩,w⟩ := rampCircuit (lowVector rampTable.1)
  exact ⟨u,v,w u v⟩

theorem pointRun :
    ∃ u, Equation pointTable.1 (lowVector pointTable.1) 413 u ∧
      Outcome (lowVector pointTable.1) 413 u 41230015 41235697 312300150000 312356970000 := by
  obtain ⟨⟨u,v⟩,w⟩ := pointCircuit (lowVector pointTable.1)
  exact ⟨u,v,w u v⟩

#print axioms rampCircuit
#print axioms pointCircuit
#print axioms rampRun
#print axioms pointRun
end Delay.Path.Decoded
