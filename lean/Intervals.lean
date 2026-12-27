import Schur
import Tiles
namespace Delay.Path

def Within (a : Edge) (D N : Int) := a.1*N ≤ D ∧ D ≤ a.2*N

theorem correction {b : Edge} {X Y : Int} (pb : 0 < b.1) (ord : b.1 ≤ b.2)
    (py : 0 ≤ Y) (z : Within b X Y) (c : Int) :
    c*c*Y ≤ up (c*c) b.1*X ∧ -(c*c*Y) ≤ up (-c*c) b.2*X := by
  have sq : 0 ≤ c*c := by
    by_cases p : 0 ≤ c
    · exact Int.mul_nonneg p p
    have := Int.mul_nonneg (show 0 ≤ -c by omega) (show 0 ≤ -c by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using this
  have l := rounded (a := c*c) pb
  have h := rounded (a := -c*c) (show 0 < b.2 by omega)
  have r : 0 ≤ up (c*c) b.1 := Int.le_of_mul_le_mul_right (by rw [Int.zero_mul]; omega) pb
  have s : up (-c*c) b.2 ≤ 0 := by
    unfold up
    rw [Int.neg_mul,Int.neg_neg]
    have := Int.ediv_nonneg sq (show 0 ≤ b.2 by omega)
    omega
  have a := Int.mul_le_mul_of_nonneg_right l py
  have e := Int.mul_le_mul_of_nonneg_right h py
  rw [Int.mul_assoc (up _ _)] at a
  rw [Int.mul_assoc (up _ _),Int.neg_mul,Int.neg_mul (c*c)] at e
  rw [← Int.neg_mul c c] at e
  exact ⟨Int.le_trans a (Int.mul_le_mul_of_nonneg_left z.1 r),
    Int.le_trans e (Int.mul_le_mul_of_nonpos_left s z.2)⟩

theorem reduceBound {a b d : Edge} {c A w D X Y : Int}
    (pa : 0 < A) (pw : 0 ≤ w) (px : 0 < X) (py : 0 ≤ Y)
    (h : Within a D (A*w)) (z : c ≠ 0 → Within b X (A*Y))
    (ok : reduce a c b = some d) :
    0 < d.1 ∧ d.1 ≤ d.2 ∧ Within d (D*X-c*A*(c*A)*Y*w) (A*(w*X)) := by
  have l := Int.mul_le_mul_of_nonneg_right h.1 (Int.le_of_lt px)
  have r := Int.mul_le_mul_of_nonneg_right h.2 (Int.le_of_lt px)
  rw [Int.mul_assoc a.1,Int.mul_assoc A] at l
  rw [Int.mul_assoc a.2,Int.mul_assoc A] at r
  by_cases e : c = 0
  · subst c
    simp [reduce,guard] at ok
    split at ok <;> simp_all [Within] <;> cases ok
  have f : 0 < b.1 ∧ b.1 ≤ b.2 ∧
      0 < a.1-up (c*c) b.1 ∧ a.1-up (c*c) b.1 ≤ a.2+up (-c*c) b.2 ∧
      (a.1-up (c*c) b.1,a.2+up (-c*c) b.2) = d := by
    simp [reduce,guard,e] at ok
    split at ok <;> simp_all <;> split at ok <;> simp_all <;> cases ok
  obtain ⟨p,q,o,u,rfl⟩ := f
  have k := correction p q (Int.mul_nonneg (Int.le_of_lt pa) py) (z e) c
  have v := Int.mul_le_mul_of_nonneg_right k.1 (Int.mul_nonneg (Int.le_of_lt pa) pw)
  have j := Int.mul_le_mul_of_nonneg_right k.2 (Int.mul_nonneg (Int.le_of_lt pa) pw)
  rw [Int.neg_mul] at j
  have eq : c*c*(A*Y)*(A*w)=c*A*(c*A)*Y*w := by ac_rfl
  rw [eq,Int.mul_assoc (up _ _),Int.mul_comm X,Int.mul_assoc A] at v j
  refine ⟨o,u,?_⟩
  simp only [Within,Int.add_mul,Int.sub_mul]; omega

#print axioms correction
#print axioms reduceBound
end Delay.Path
