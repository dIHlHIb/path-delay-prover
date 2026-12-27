import Wiring
namespace Delay.Path.Site

variable {p : Net} {i : Nat} {u v z : Box} (w : Site p i u v z) {s : Int}

theorem outputFlux (sign : s = -1 ∨ s = 1) :
    s*w.total ≤ w.q.bound (flux p i s u v z) := by
  by_cases h : p.stack i = 0
  · simp only [total,flux,h,beq_self_eq_true,↓reduceIte,Int.zero_add]
    have t := w.driven sign
    rw [h] at t
    exact t
  simp only [total,flux,show (p.stack i == 0) = false by simp [h],Bool.false_eq_true,
    ↓reduceIte,show ((0:Nat) == 2) = false by rfl,show ((0:Nat) == 3) = false by rfl,
    Bias.add,Int.mul_add s w.parallel]
  exact Int.add_le_add (w.parallelCurrent h sign) (w.driven sign)

theorem seriesBound (h : p.stack i ≠ 0) (sign : s = -1 ∨ s = 1) :
    (-s)*w.series ≤ w.q.bound (current u
      (device (-s) (p.stack i) (if p.stack i == 1 then strength i else 98-strength i)
        (p.g i).th[if p.stack i<0 then 1 else 0]! v z)) := by
  have e := w.q.branch w.ordered (show -s = -1 ∨ -s = 1 by omega) (polar h)
    (show 0 ≤ (if p.stack i == 1 then strength i else 98-strength i) by
      unfold strength; split <;> split <;> decide)
    (w.thresholds (if p.stack i<0 then 1 else 0) (by split <;> split <;> decide))
    w.output (w.node h)
  apply Int.le_trans _ e
  rcases polar h with a|a <;> simp [series,drive,oppose,a]

theorem nodeFlux (h : p.stack i ≠ 0) (sign : s = -1 ∨ s = 1) :
    s*(w.partner-w.series) ≤ w.q.bound (flux p i s u v z 2) := by
  simp only [flux,show (p.stack i == 0) = false by simp [h],Bool.false_eq_true,↓reduceIte,
    beq_self_eq_true,Bias.add,Int.mul_sub s]
  rw [Int.sub_eq_add_neg,Int.add_comm,← Int.neg_mul]
  exact Int.add_le_add (w.seriesBound h sign) (w.railCurrent h sign)

theorem stackFlux (h : p.stack i = 1) (sign : s = -1 ∨ s = 1) :
    s*(w.total-w.series+w.partner) ≤ w.q.bound (flux p i s u v z 3) := by
  have nz : p.stack i ≠ 0 := by omega
  have a : s*w.oppose ≤ w.q.bound (current u
      (device s (-1) (98-strength i) (p.g i).th[1]! v
        (if p.stack i == -1 then z else ground))) :=
    w.q.branch w.ordered sign (Or.inl rfl) (by unfold strength; split <;> decide)
      (w.thresholds 1 (by split <;> decide)) w.output w.opposeNode
  have eq : w.total-w.series+w.partner = w.parallel+(w.partner+w.oppose) := by
    simp only [total,series,h,beq_self_eq_true,show ((1:Int)==0) = false by decide,
      Bool.false_eq_true,↓reduceIte]; omega
  simp only [eq,flux,show (p.stack i == 0) = false by simp [nz],Bool.false_eq_true,
    ↓reduceIte,show ((3:Nat) == 2) = false by rfl,beq_self_eq_true,Bias.add,
    Int.mul_add s w.parallel,Int.mul_add s w.partner]
  exact Int.add_le_add (w.parallelCurrent nz sign) (Int.add_le_add (w.railCurrent nz sign) a)

#print axioms outputFlux
#print axioms nodeFlux
#print axioms stackFlux
end Delay.Path.Site
