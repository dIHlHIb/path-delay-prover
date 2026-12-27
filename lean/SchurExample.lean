import Elimination
namespace Delay.Path.Message

def first := (boundary 0).eliminate 0 S 2300000000000
def last := (boundary 0).eliminate 0 S 4300000000000
def link := 100000000000
def leftBand : Edge := (990000000000,990000000000)
def finalBand : Edge := (980000000000,980000000000)

theorem routes : Route first (link*1) 2 3 ∧ Route last (link*1) 4 3 := by
  constructor
  · exact Route.extend (Route.start 0 0 2 (by decide)) (by decide) (by decide) (by decide)
  exact Route.extend (Route.start 0 0 4 (by decide)) (by decide) (by decide) (by decide)

theorem intervals :
    Correction 1 link first (S,S) leftBand ∧ Correction 1 link last leftBand finalBand := by
  constructor
  · exact Correction.pivot (S,S) (by intro _; unfold Within; decide) (by decide +kernel)
  exact Correction.pivot (S,S) (by intro _; unfold Within; decide) (by decide +kernel)

theorem exampleVoltage :
    1*3 ≤ 1*linear 1 0 (mapE (solve finalBand) (plus (plus (4,4) (-2,-2) link) (-4,-4) link)) :=
  voltageBound (C := S) (H := 3600000000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    routes.1 routes.2 (by decide) (by decide) (by unfold Within; decide)
    intervals.1 intervals.2 (by decide) (by unfold cap; decide) (by unfold cap; decide)

#print axioms routes
#print axioms intervals
#print axioms exampleVoltage
end Delay.Path.Message
