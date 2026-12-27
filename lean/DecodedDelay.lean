import Decoded
namespace Delay.Path

-- The clock argument of checked_delay, separated from text decoding.
theorem clockFromTicks {p : Net} {x : Trace} {l h : Int} (val : p.valid = true)
    (tick : l ≤ x.hitLo ∧ x.hitHi ≤ h) : Physical p x (lower p l) (upper p h) := by
  simp only [Net.valid, inRange, Bool.and_eq_true, decide_eq_true_eq] at val
  intro t q r d hq hd al ah lo hi
  have hr : 0 ≤ r := Int.le_trans (Int.mul_nonneg (by omega) (by omega)) lo
  have hl := ramp_between (u := p.m*parts) (t := l*q) (q := q) lo hi |>.1
  have hh := ramp_between (u := p.m*parts) (t := h*q) (q := q) lo hi |>.2
  simp only [scale_clock _ _ _ _ _ (Int.le_of_lt hq)] at hl hh
  have hmul := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hd)
  have left := clock_mono (u := p.m*parts) (q := q)
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right tick.1 (Int.le_of_lt hq)) al) hr (Int.le_of_lt hd)
  have right := clock_mono (u := p.m*parts) (q := q)
    (Int.le_trans ah (Int.mul_le_mul_of_nonneg_right tick.2 (Int.le_of_lt hq))) hr (Int.le_of_lt hd)
  constructor
  · refine Int.le_trans ?_ (Int.le_trans hl left)
    unfold lower
    exact Int.le_min.mpr ⟨Int.mul_le_mul_of_nonneg_right (Int.min_le_left _ _) hmul,
      Int.mul_le_mul_of_nonneg_right (Int.min_le_right _ _) hmul⟩
  · refine Int.le_trans (Int.le_trans right hh) ?_
    unfold upper
    exact Int.max_le.mpr ⟨Int.mul_le_mul_of_nonneg_right (Int.le_max_left _ _) hmul,
      Int.mul_le_mul_of_nonneg_right (Int.le_max_right _ _) hmul⟩

theorem decodedDelay {p : Net} {a b : Int} {bs : List Slab} {v : Values} {x : Signal}
    (ok : p.valid = true)
    (pass : accepts (slab p) (window p a b) p.initial bs = true)
    (co : Coherent (v.trace 0 0))
    (maj : Majorants p.m (slab p) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 p.initial)
    (e : Reads x v p.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧ Models p (v.trace l h) ∧
      a ≤ l ∧ h ≤ b ∧ Physical p (v.trace l h) (lower p a) (upper p b) := by
  have ode := faces co maj
  obtain ⟨f,l,h,c,g,y,z⟩ := certifiedFirst pass ode start e
  exact ⟨f,l,h,actualHit c,c,⟨ode,joined _ _ _,g,start⟩,y,z,clockFromTicks ok ⟨y,z⟩⟩

#print axioms clockFromTicks
#print axioms decodedDelay
end Delay.Path
