import DeviceBound
namespace Delay.Path

theorem gateRange {u : Box} {l h : Int} (ord : u.ordered = true) (p : 0 ≤ l) (q : 0 ≤ h)
    (r : Bool) :
    (l+h)*endOf u.lo r ≤ gate u l h r ∧ gate u l h r ≤ (l+h)*endOf u.hi r := by
  have g : endOf u.lo r ≤ endOf u.hi r := by
    simp only [Box.ordered,Bool.and_eq_true,decide_eq_true_eq] at ord
    cases r
    · exact ord.1.1
    exact ord.2
  have := Int.mul_le_mul_of_nonneg_left g p
  have := Int.mul_le_mul_of_nonneg_left g q
  unfold gate
  rw [Int.add_mul,Int.add_mul]
  omega

def scaleCurrent (a b c : Int) (v : Edge) :=
  c*c*(100*S*linearValue a b v.1 v.2)

theorem linearMono {a b x y X Y : Int} (pa : 0 ≤ a) (pb : 0 ≤ b) (l : x ≤ X) (h : y ≤ Y) :
    linearValue a b x y ≤ linearValue a b X Y :=
  Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add (Int.mul_le_mul_of_nonneg_left l pa) (Int.mul_le_mul_of_nonneg_left h pb))
    (squarePos _)) (Int.add_nonneg pa pb)

theorem distribute (a b c e f x y : Int) :
    linearValue a b (c*x+e*f) (c*y+e*f) =
      c*linearValue a b x y+sq (sq (a+b))*(e*f) := by
  have l : a*(c*x+e*f)+b*(c*y+e*f)=c*(a*x+b*y)+(a+b)*(e*f) := by
    rw [Int.mul_add,Int.mul_add,Int.mul_add,Int.add_mul,Int.mul_left_comm a c,Int.mul_left_comm b c]
    omega
  unfold linearValue
  rw [l,Int.mul_add (sq _),Int.mul_add (a+b)]
  unfold sq
  congr 1 <;> ac_rfl

theorem outward {a b c x y d E l r : Int} (pa : 0 ≤ a) (pb : 0 ≤ b) (_pc : 0 < c)
    (major : 4*d ≤ 4*linearValue a b x y+sq (sq (a+b))*(c*c*E))
    (left : 4*x+c*c*E ≤ c*c*(400*S*l)) (right : 4*y+c*c*E ≤ c*c*(400*S*r)) :
    d ≤ scaleCurrent a b c (l,r) := by
  have z := linearMono pa pb left right
  rw [distribute] at z
  have eq : linearValue a b (c*c*(400*S*l)) (c*c*(400*S*r)) =
      4*scaleCurrent a b c (l,r) := by
    unfold scaleCurrent linearValue
    dsimp only
    rw [show (400:Int)=4*100 by decide]
    rw [Int.mul_add (sq _),Int.mul_add (a+b)]
    rw [Int.mul_add (sq _),Int.mul_add (a+b),Int.mul_add (100*S),Int.mul_add (c*c),Int.mul_add 4]
    congr 1 <;> ac_rfl
  rw [eq] at z
  omega

theorem ceiling {c x y E : Int} (p : 0 < c) (z : x ≤ c*c*y) :
    4*x+c*c*E ≤ c*c*(400*S*up (4*y+E) (400*S)) := by
  have r := Int.mul_le_mul_of_nonneg_left (rounded (a := 4*y+E) (by decide : 0 < 400*S))
    (Int.le_of_lt (Int.mul_pos p p))
  rw [Int.mul_add,Int.mul_left_comm (c*c) 4,Int.mul_comm _ (400*S)] at r
  omega

#print axioms gateRange
#print axioms outward
#print axioms ceiling
end Delay.Path
