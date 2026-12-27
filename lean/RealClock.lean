import RealTouch
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {q : Params p} {T t y : R} {a b : Int}

-- Times are in ticks. T is the duration in fs. The common denominator
-- 10000*m*parts converts the resulting numerator to ps.
def watch (p : Net) (T t : R) :=
  let rest := pos (t-Z (10*(p.m*parts)))
  (t-rest-Z (5*(p.m*parts)))*T+rest*Z 10000
def ps (p : Net) (num : R) := num*inv (Z (10000*(p.m*parts)))
def delayPS (q : Params p) (t : R) := ps p (watch p q.duration t)

theorem watchMono (p : Net) (v : 0≤T) (g : t≤y) : watch p T t≤watch p T y := by
  let z := Z (10*(p.m*parts))
  have m : pos (t-z)≤pos (y-z) := posLe (tr (Flow.lower g (refl _)) (posUp _)) (posN _)
  have w : pos (y-z)-pos (t-z) ≤ y-t :=
    tr (mag _) (nonexp (by rw [show y-z-(t-z)=y-t by cring,absP (sub_nonneg g)]; exact refl _))
  exact add_le_add (mr (lin w (by unfold z; cring)) v) (mr m (znn (by decide : (0:Int)≤10000)))

theorem watchInt (p : Net) (T t : Int) : watch p (Z T) (Z t)=Z (delay (p.m*parts) t T) := by
  let z := 10*(p.m*parts)
  have e : pos (Z t-Z z)=Z (max 0 (t-z)) := by
    rw [← ZS]; unfold pos; split
    · rename_i h
      rw [Int.max_eq_right (ofZ (by rw [Z0]; exact h))]
    rename_i h
    have g : t-z≤0 := by
      by_cases w : 0≤t-z
      · exact absurd (znn w) h
      omega
    rw [Int.max_eq_left g,Z0]
  have m : min t z=t-max 0 (t-z) := by omega
  simp only [watch,delay,clock,Int.mul_one]
  rw [e,m,ZA,ZM _ T,ZM (max _ _),ZS,ZS]

theorem watchRange (q : Params p) (t : R) :
    let x := watch p (Z p.duration.1) t
    let y := watch p (Z p.duration.2) t
    In x y (watch p q.duration t) ∨ In y x (watch p q.duration t) := by
  let r := pos (t-Z (10*(p.m*parts)))
  let v := t-r-Z (5*(p.m*parts))
  have mono (a b : R) (h : a≤b) (hv : 0≤v) :
      watch p a t ≤ watch p b t := add_le_add (ml hv h) (refl _)
  have anti (a b : R) (h : a≤b) (hv : v≤0) :
      watch p b t ≤ watch p a t := by
    apply add_le_add _ (refl _)
    exact lin (ml (sub_nonneg hv) h) (by unfold v r; cring)
  rcases le_total 0 v with e|e
  · exact .inl ⟨mono _ _ q.rise.1 e,mono _ _ q.rise.2 e⟩
  exact .inr ⟨anti _ _ q.rise.2 e,anti _ _ q.rise.1 e⟩

theorem clockInterval (ok : p.valid=true) (q : Params p) (w : In (Z a) (Z b) t) :
    In (ps p (Z (Path.lower p a))) (ps p (Z (upper p b))) (delayPS q t) := by
  have g : 0≤q.duration := by
    apply tr _ q.rise.1
    simp only [Net.valid,inRange,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact znn (by omega)
  have d := nz (zp (Int.mul_pos (by decide : (0:Int)<10000) (clockPos ok)))
  constructor
  · apply mr _ d
    apply tr _ (watchMono p g w.1)
    have z := watchRange q (Z a)
    dsimp only at z
    rw [watchInt,watchInt] at z
    rcases z with z|z <;> exact tr (zle (by unfold Path.lower; omega)) z.1
  apply mr _ d
  apply tr (watchMono p g w.2)
  have z := watchRange q (Z b)
  dsimp only at z
  rw [watchInt,watchInt] at z
  rcases z with z|z <;> exact tr z.2 (zle (by unfold upper; omega))

#print axioms watchInt
#print axioms clockInterval
end Delay.Path.Circuit
