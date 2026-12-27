import Derived
namespace Delay

-- a and b are complementary barycentric numerators before the step.
def slope (a b : Int) (v : Edge) := (2*a-1)*v.1 + (2*b+1)*v.2

theorem midpoint (f : Curve) (a b : Int) :
    f.eval (a-1) (b+1) - f.eval a b =
      slope a b (f.b-f.a,f.c-f.b) := by
  simp only [Curve.eval,slope,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one,
    Int.one_mul,Int.mul_assoc,Int.mul_left_comm b a]
  omega

theorem derivative (f : Curve) (m s a b : Int) (v : Edge) :
    2*m*(s*f.eval (a-1) (b+1)-s*f.eval a b) =
    slope a b v+slope a b (gap f (2*m*s) v) := by
  rw [← Int.mul_sub,midpoint]
  simp only [slope,gap,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm]
  omega

def sideVal (t : Trace) (k i : Nat) (a b s : Int) :=
  if 0 < s then t.ceil k i a b else -t.floor k i a b

def inside (t : Trace) (k : Nat) (w : Slab) (a b : Int) :=
  ∀ i (h : i < w.size) s, s = -1 ∨ s = 1 →
    sideVal t k i a b s ≤ s*(w[i].side s).eval a b

-- Rounding consistency when the same rational point is expressed
-- with a larger denominator. Applies to the two signed ceilings.
def Coherent (t : Trace) :=
  ∀ k i a b s, 0 ≤ a → 0 ≤ b → 0 < a+b → s = -1 ∨ s = 1 →
    ∀ c : Int, 0 < c →
      c*c*(sideVal t k i a b s-1) < sideVal t k i (c*a) (c*b) s ∧
      sideVal t k i (c*a) (c*b) s ≤ c*c*sideVal t k i a b s

-- A signed affine majorant for each face. The Lipschitz correction
-- allows interior points. The additive error is half a slope unit.
def Majorants (m : Int) (r : Margins) (t : Trace) :=
  0 < m ∧ ∀ k w es, w.all Box.ordered = true → r k w = some es →
    ∃ L : Int, 0 < L ∧ ∀ a b : Int, 0 < a → 0 ≤ b → L ≤ a+b → inside t k w a b →
    ∀ i (hi : i < w.size) s, s = -1 ∨ s = 1 →
    let y := sideVal t k i a b s
    let y' := sideVal t k i (a-1) (b+1) s
    let f := w[i].side s
    let D := a+b
    ∃ v, gap f (2*m*s) v ∈ es ∧
      D*(2*m*(y'-y)) ≤ D*(slope a b v+D)+L*(s*f.eval a b-y)

theorem nextSide {f : Curve} {m s a b L y z : Int} {v : Edge}
    (p : 0 < m) (u : 0 < a) (w : 0 ≤ b) (fine : L ≤ a+b)
    (now : y ≤ s*f.eval a b) (ok : strict (gap f (2*m*s) v) = true)
    (e : (a+b)*(2*m*(z-y)) ≤ (a+b)*(slope a b v+(a+b))+L*(s*f.eval a b-y)) :
    z ≤ s*f.eval (a-1) (b+1) := by
  let D := a+b
  let g := gap f (2*m*s) v
  have pw : 0 < D := by unfold D; omega
  have d : D ≤ slope a b g := by
    have x : 0 < g.1 ∧ 0 < g.2 := by
      simpa only [strict,Bool.and_eq_true,decide_eq_true_eq,g] using ok
    have l := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g.1 by omega) (show 0 ≤ 2*a-1 by omega)
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g.2 by omega) (show 0 ≤ 2*b+1 by omega)
    unfold D slope; omega
  have l : L ≤ D*(2*m) := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2*m by omega) (Int.le_of_lt pw)
    unfold D at *; omega
  have t := Int.mul_le_mul_of_nonneg_right l (show 0 ≤ s*f.eval a b-y by omega)
  have r := Int.mul_le_mul_of_nonneg_left d (Int.le_of_lt pw)
  have h := derivative f m s a b v
  have h' := congrArg (D*·) h
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pw (show 0 < 2*m by omega))
  unfold D g at *
  simp only [← Int.mul_assoc,Int.mul_sub,Int.mul_add] at h' e t r ⊢
  omega

#print axioms midpoint
#print axioms derivative
#print axioms nextSide
end Delay
