import Chord
import Prefix
namespace Delay.Path

theorem upperDiff {x y P E : Int} (p : 0 ≤ P) (px : x ≤ P) (_py : y ≤ P)
    (e : 0 ≤ E) (h : 4*(x-y) ≤ E) :
    4*(hinge x-hinge y) ≤ 2*P*E := by
  let a := max 0 x
  let b := max 0 y
  by_cases l : x ≤ y
  · have := squareMono l
    have := Int.mul_nonneg (show 0 ≤ 2*P by omega) e
    omega
  have z := Int.mul_le_mul (show a+b ≤ 2*P by unfold a b; omega)
    (show 4*(a-b) ≤ E by unfold a b; omega) (by unfold a b; omega) (by omega)
  change 4*(a*a-b*b) ≤ _
  rw [Int.mul_left_comm,Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm b a] at z
  omega

def chord (a b : Int) (f : Curve) := (a+b)*(a*f.a+b*f.c)
def blend (a b : Int) (f : Curve) := (a+b)*(sq (a+b)*(a*hinge f.a+b*hinge f.c))

structure Shape (f : Curve) (P B D : Int) : Prop where
  peak : 0 ≤ P
  top : f.high ≤ P
  bend : absI f.bend ≤ B
  span : absI f.span ≤ D

theorem bendEq (f : Curve) (a b : Int) :
    chord a b f - f.eval a b = a*b*f.bend := by
  simp only [chord,Curve.eval,Curve.bend,Int.mul_add,Int.mul_sub,Int.add_mul,
    Int.mul_assoc,Int.mul_left_comm b a,Int.mul_left_comm _ 2]
  omega

variable {a b P B D : Int} {f : Curve}

theorem bendCost (u : 0 ≤ a) (v : 0 ≤ b) (h : Shape f P B D) :
    let E := sq (sq (a+b))*(2*P*B)
    4*(hinge (f.eval a b)-hinge (chord a b f)) ≤ E ∧
    4*(hinge (chord a b f)-hinge (f.eval a b)) ≤ E := by
  have l := h.bend
  have z := h.top
  unfold absI at l
  unfold Curve.high at z
  have t := Int.mul_le_mul_of_nonneg_right (amgm a b) (show 0 ≤ B by omega)
  rw [Int.mul_assoc] at t
  have j := Int.mul_le_mul_of_nonneg_left (show f.bend ≤ B by omega) (Int.mul_nonneg u v)
  have k := Int.mul_le_mul_of_nonneg_left (show -f.bend ≤ B by omega) (Int.mul_nonneg u v)
  rw [Int.mul_neg] at k
  have d := bendEq f a b
  have q : f.eval a b ≤ sq (a+b)*P := convexBound u v (by omega) (by omega) (by omega)
  have w : chord a b f ≤ sq (a+b)*P := by
    have g := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (show f.a ≤ P by omega) u)
      (Int.mul_le_mul_of_nonneg_left (show f.c ≤ P by omega) v)
    rw [← Int.add_mul] at g
    unfold chord sq
    rw [Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left g (by omega)
  have gp := Int.mul_nonneg (squarePos (a+b)) h.peak
  have ge := Int.mul_nonneg (squarePos (a+b)) (show 0 ≤ B by omega)
  have eq : sq (sq (a+b))*(2*P*B) = 2*(sq (a+b)*P)*(sq (a+b)*B) := by
    unfold sq; ac_rfl
  dsimp only
  rw [eq]
  exact ⟨upperDiff gp q w ge (by omega),upperDiff gp w q ge (by omega)⟩

theorem chordCost (u : 0 ≤ a) (v : 0 ≤ b) (p : 0 < a+b) (h : Shape f P B D) :
    hinge (chord a b f) ≤ blend a b f ∧
    4*(blend a b f-hinge (chord a b f)) ≤ sq (sq (a+b))*min (sq D) (4*sq P) := by
  have z := h.top
  unfold Curve.high at z
  have t := deficit (x := f.a) (y := f.c) u v h.peak (by omega) (by omega) h.span
  unfold chord blend
  rw [hingeScale p,Int.mul_left_comm (a+b) (sq _)]
  refine ⟨Int.mul_le_mul_of_nonneg_left (convexHinge u v _ _) (squarePos _),?_⟩
  have e := Int.mul_le_mul_of_nonneg_left t (squarePos (a+b))
  rw [Int.mul_left_comm _ 4,Int.mul_sub,← Int.mul_assoc (sq _) (sq _)] at e
  exact e

#print axioms upperDiff
#print axioms bendCost
#print axioms chordCost
end Delay.Path
