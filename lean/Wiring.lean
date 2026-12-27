import Bias
namespace Delay.Path

def strength (i : Nat) : Int := if i%2 == 1 then 56 else 42

structure Site (p : Net) (i : Nat) (u v z : Box) where
  q : Bias
  x : Int
  inner : Int
  t : Nat → Int
  ordered : u.ordered = true
  output : q.within v x
  node : p.stack i ≠ 0 → q.within z inner
  thresholds : ∀ j, j < (if p.stack i == 0 then 2 else 4) →
    q.threshold (p.g i).th[j]! (t j)

namespace Site
variable {p : Net} {i : Nat} {u v z : Box} (w : Site p i u v z)

def drive := w.q.injection 1 (strength i) (w.q.gate u) w.x
  (if p.stack i == 1 then w.inner else w.q.V) (w.t 0)
def oppose := w.q.injection (-1) (98-strength i) (w.q.gate u) w.x
  (if p.stack i == -1 then w.inner else 0) (w.t 1)
def onRail := if p.stack i == 1 then w.q.V else 0
def partner := w.q.injection (p.stack i) (if p.stack i == 1 then strength i else 98-strength i)
  w.onRail w.inner w.onRail (w.t 2)
def parallel := w.q.injection (-(p.stack i)) (if p.stack i == 1 then 98-strength i else strength i)
  w.onRail w.x (if p.stack i == 1 then 0 else w.q.V) (w.t 3)

def total := (if p.stack i == 0 then 0 else w.parallel)+(w.drive+w.oppose)
def series := if p.stack i == 1 then w.drive else w.oppose

theorem polar (h : p.stack i ≠ 0) : p.stack i = -1 ∨ p.stack i = 1 := by
  simp only [Net.stack] at *
  split <;> simp_all
  exact (Classical.em _).symm

theorem on (h : p.stack i ≠ 0) :
    let f := if p.stack i == 1 then supply else ground
    f.ordered = true ∧ w.q.within f w.onRail ∧ w.q.gate f = w.onRail := by
  rcases polar h with e|e
  · simp only [e,onRail,show ((-1:Int)==1)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact ⟨by decide,w.q.earth⟩
  simp only [e,onRail,beq_self_eq_true,↓reduceIte]
  exact ⟨by decide,w.q.power⟩

theorem driveNode :
    w.q.within (if p.stack i == 1 then z else supply)
      (if p.stack i == 1 then w.inner else w.q.V) := by
  split
  · rename_i e; exact w.node (by simp at e; omega)
  exact w.q.power.1

theorem opposeNode :
    w.q.within (if p.stack i == -1 then z else ground)
      (if p.stack i == -1 then w.inner else 0) := by
  split
  · rename_i e; exact w.node (by simp at e; omega)
  exact w.q.earth.1

variable {s : Int}

theorem driven (sign : s = -1 ∨ s = 1) :
    s*(w.drive+w.oppose) ≤ w.q.bound (current u
      (device s 1 (strength i) (p.g i).th[0]! v (if p.stack i == 1 then z else supply))
      (some (device s (-1) (98-strength i) (p.g i).th[1]! v
        (if p.stack i == -1 then z else ground)))) :=
  w.q.pair w.ordered sign (by unfold strength; split <;> decide)
    (by unfold strength; split <;> decide) (w.thresholds 0 (by split <;> decide))
    (w.thresholds 1 (by split <;> decide)) w.output w.driveNode w.opposeNode

theorem railCurrent (h : p.stack i ≠ 0) (sign : s = -1 ∨ s = 1) :
    let f := if p.stack i == 1 then supply else ground
    s*w.partner ≤ w.q.bound (current f
      (device s (p.stack i) (if p.stack i == 1 then strength i else 98-strength i)
        (p.g i).th[2]! z f)) := by
  obtain ⟨ord,r,e⟩ := w.on h
  have a := w.q.branch ord sign (polar h)
    (show 0 ≤ (if p.stack i == 1 then strength i else 98-strength i) by
      unfold strength; split <;> split <;> decide)
    (w.thresholds 2 (by simp [h])) (w.node h) r
  rw [e] at a
  exact a

theorem parallelCurrent (h : p.stack i ≠ 0) (sign : s = -1 ∨ s = 1) :
    s*w.parallel ≤ w.q.bound (current (if p.stack i == 1 then supply else ground)
      (device s (-p.stack i) (if p.stack i == 1 then 98-strength i else strength i)
        (p.g i).th[3]! v (if p.stack i == 1 then ground else supply))) := by
  obtain ⟨ord,_,e⟩ := w.on h
  have y : w.q.within (if p.stack i == 1 then ground else supply)
      (if p.stack i == 1 then 0 else w.q.V) := by
    split
    · exact w.q.earth.1
    exact w.q.power.1
  have a := w.q.branch ord sign (show -p.stack i = -1 ∨ -p.stack i = 1 by have := polar h; omega)
    (show 0 ≤ (if p.stack i == 1 then 98-strength i else strength i) by
      unfold strength; split <;> split <;> decide)
    (w.thresholds 3 (by simp [h])) w.output y
  rw [e] at a
  exact a

#print axioms driven
#print axioms railCurrent
#print axioms parallelCurrent
end Site
end Delay.Path
