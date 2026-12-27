import RealDelay
import DecodedDelay
namespace Delay.Path

-- The delay stream has denominator 10000 * (m * parts) * n² in ps.
def RealBounds (p : Net) {x : Signal} (f : First x) (L H : Int) :=
  ∀ r : Rise p, Converges (elapsed f r) ∧
    ∀ k : Int, 0 < k → ∃ N, 0 < N ∧ ∀ n, N ≤ n →
      k*(L*(n*n)-elapsed f r n) ≤ n*n ∧ elapsed f r n ≤ H*(n*n)

theorem realBounds {p : Net} {x : Signal} {f : First x} {v : Values} {l h L H : Int}
    (valid : p.valid = true) (c : f.Round l h)
    (b : Physical p (v.trace l h) L H) : RealBounds p f L H := by
  let u := p.m*parts
  have pu : 0 < u := clockPos valid
  let B := 40000+5*u
  have pb : 0 < B := by unfold B; omega
  intro r
  refine ⟨clockCauchy valid c r,?_⟩
  intro k pk
  have z := Int.mul_pos pb pk
  obtain ⟨N,pn,e⟩ := approach c _ z
  refine ⟨N,pn,?_⟩
  intro n hn
  have p : 0 < n := by omega
  have m := f.nonneg n p
  have w := r.between n p
  have a := limits valid r p
  have d := b (h*n) n (r.fs n) n p p (Int.mul_le_mul_of_nonneg_right c.order (by omega))
    (Int.le_refl _) w.1 w.2
  have y := b (l*n) n (r.fs n) n p p (Int.le_refl _)
    (Int.mul_le_mul_of_nonneg_right c.order (by omega)) w.1 w.2
  have g := ((c.high h).mp (Int.le_refl _)) n p
  refine ⟨?_,Int.le_trans (clock_mono g a.1 (Int.le_of_lt p)) d.2⟩
  have t := clockLip (Int.le_of_lt pu) (Int.le_of_lt p) (Int.mul_nonneg c.pos (Int.le_of_lt p))
    m a.1 a.2 z (e n hn) (s := r.fs n) (by rw [Int.sub_self,Int.mul_zero]; omega)
    (by rw [Int.sub_self,Int.mul_zero]; omega)
  rw [Int.mul_assoc B k] at t
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_right y.1 _) (Int.le_of_lt pk))
    (Int.le_of_mul_le_mul_left t pb)

theorem firstRealDelay {p : Net} {a b : Int} {data : String} {v : Values} {x : Signal}
    (ok : check p a b data = true) (co : Coherent (v.trace 0 0))
    (maj : Majorants p.m (slab p) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 p.initial)
    (e : Reads x v p.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧
      a ≤ l ∧ h ≤ b ∧ RealBounds p f (lower p a) (upper p b) := by
  obtain ⟨f,l,h,j,c,_,lo,hi,z⟩ := movingDelay ok co maj start e
  exact ⟨f,l,h,j,c,lo,hi,realBounds ((Bool.and_eq_true _ _).mp ok).1 c z⟩

def fixedRise (p : Net) (t : Int) (h : p.duration.1 ≤ t) (g : t ≤ p.duration.2) : Rise p where
  fs := fun n => t*n
  between := fun _ q => ⟨Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt q),
    Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt q)⟩
  converges := by
    intro k _
    refine ⟨1,by decide,?_⟩
    intro n m a b
    rw [Int.mul_right_comm t,Int.sub_self,Int.mul_zero]
    exact Int.mul_pos (by omega) (by omega)

example : Rise Decoded.inRamp := fixedRise _ 29500 (by decide) (by decide)

#print axioms realBounds
#print axioms firstRealDelay
#print axioms fixedRise
end Delay.Path
