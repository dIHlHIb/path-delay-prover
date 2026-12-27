import Padding
import Tiles
namespace Delay.Path

def penalty (w P B D : Int) :=
  2*P*B + if w < 0 then min (sq D) (4*sq P) else 0

theorem signedCost {a b P B D : Int} {f : Curve} (u : 0 ≤ a) (v : 0 ≤ b) (p : 0 < a+b)
    (h : Shape f P B D) (w : Int) :
    w*(4*(hinge (f.eval a b)-blend a b f)) ≤
      absI w*(sq (sq (a+b))*penalty w P B D) := by
  have d := bendCost u v h
  have z := chordCost u v p h
  dsimp only at d
  unfold penalty
  split
  · rename_i k
    rw [Int.mul_add (sq _),show absI w = -w by unfold absI; omega,Int.neg_mul,← Int.mul_neg]
    apply Int.mul_le_mul_of_nonpos_left (by omega)
    omega
  rename_i k
  rw [Int.add_zero,show absI w = w by unfold absI; omega]
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  omega

def argLine (d : Device) (x v : Curve) :=
  x.zip v (fun a b => d.pol*(a+b-S)-d.low)

def peak (l h : Curve) := max 0 (max l.high h.high)
def width (l h : Curve) := max (absI l.span) (absI h.span)
def turn (l h : Curve) := max (absI l.bend) (absI h.bend)
def term (w : Int) (l h : Curve) := penalty w (peak l h) (turn l h) (width l h)

def mix (l h : Curve) (u v z : Int) :=
  l.zip h (fun x y => u*x+v*y-z)

theorem convexAbs {a b x y P : Int} (u : 0 ≤ a) (v : 0 ≤ b)
    (l : absI x ≤ P) (h : absI y ≤ P) :
    absI (a*x+b*y) ≤ (a+b)*P := by
  unfold absI at *
  have := Int.mul_le_mul_of_nonneg_left (show x ≤ P by omega) u
  have := Int.mul_le_mul_of_nonneg_left (show -x ≤ P by omega) u
  have := Int.mul_le_mul_of_nonneg_left (show y ≤ P by omega) v
  have := Int.mul_le_mul_of_nonneg_left (show -y ≤ P by omega) v
  rw [Int.add_mul]; simp only [Int.mul_neg] at *
  omega

theorem mixedShape {u v z : Int} (a : 0 ≤ u) (b : 0 ≤ v) (d : 0 ≤ z) (l h : Curve) :
    Shape (mix l h u v z) ((u+v)*peak l h) ((u+v)*turn l h) ((u+v)*width l h) := by
  refine ⟨Int.mul_nonneg (by omega) (by unfold peak; omega),?_,?_,?_⟩
  · have step (x y : Int) (lx : x ≤ l.high) (hy : y ≤ h.high) :
        u*x+v*y-z ≤ (u+v)*peak l h := by
      have := Int.mul_le_mul_of_nonneg_left (show x ≤ peak l h by unfold peak; omega) a
      have := Int.mul_le_mul_of_nonneg_left (show y ≤ peak l h by unfold peak; omega) b
      rw [Int.add_mul]; omega
    have := step l.a h.a (by unfold Curve.high; omega) (by unfold Curve.high; omega)
    have := step l.b h.b (by unfold Curve.high; omega) (by unfold Curve.high; omega)
    have := step l.c h.c (by unfold Curve.high; omega) (by unfold Curve.high; omega)
    unfold mix Curve.high Curve.zip
    dsimp only; omega
  · rw [show (mix l h u v z).bend=u*l.bend+v*h.bend by
      simp only [mix,Curve.zip,Curve.bend,Int.mul_sub,Int.mul_add,Int.mul_left_comm u 2,
        Int.mul_left_comm v 2]; omega]
    exact convexAbs a b (Int.le_max_left _ _) (Int.le_max_right _ _)
  rw [show (mix l h u v z).span=u*l.span+v*h.span by
    simp only [mix,Curve.zip,Curve.span,Int.mul_sub]; omega]
  exact convexAbs a b (Int.le_max_left _ _) (Int.le_max_right _ _)

theorem scalePenalty {c : Int} (e : 0 < c) (w P B D : Int) :
    penalty w (c*P) (c*B) (c*D) = c*c*penalty w P B D := by
  have h (x : Int) : sq (c*x) = c*c*sq x := by unfold sq; ac_rfl
  have m (x y : Int) : min (c*c*x) (c*c*y) = c*c*min x y := by
    have f := Int.le_of_lt (Int.mul_pos e e)
    by_cases t : x ≤ y
    · rw [Int.min_eq_left t,Int.min_eq_left (Int.mul_le_mul_of_nonneg_left t f)]
    rw [Int.min_eq_right (show y ≤ x by omega),
      Int.min_eq_right (Int.mul_le_mul_of_nonneg_left (by omega) f)]
  unfold penalty
  rw [h,h,Int.mul_left_comm 4 (c*c),m,Int.mul_add]
  split
  · congr 1; ac_rfl
  rw [Int.mul_zero]; congr 1; ac_rfl

#print axioms signedCost
#print axioms mixedShape
#print axioms scalePenalty
end Delay.Path
