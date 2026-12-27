import Derived
import Interface
namespace Delay.Sample

def rampSignal : Signal where
  val := fun _ j => D*j
  B := D
  pos := by decide
  zero := by intros; simp
  step := by intros; unfold D S; simp only [Int.mul_add,Int.mul_one]; omega
  agree := by
    intro n m t j _ h _ _ l u
    rw [Int.add_mul,Int.one_mul] at u
    rw [Int.mul_left_comm n D,Int.mul_left_comm m D,Int.mul_comm n j,Int.mul_comm m t]
    unfold D S; omega

def linear : Values := ⟨fun _ t d => D*t*d,fun _ t d => D*t*d⟩

theorem linearExact (k i : Nat) (a b : Int) :
    linear.low i (k*(a+b)+b) (a+b) = line k i a b := by
  unfold linear line Curve.eval
  dsimp only
  have d : D = D/2+D/2 := by decide
  generalize D/2 = w at d ⊢
  rw [d]
  simp only [show (2:Int)=1+1 by decide,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem old : linear.trace 5 5 = signal := by
  unfold Values.trace signal
  congr 1
  all_goals funext k i a b; exact linearExact k i a b

theorem reads : Reads rampSignal linear 0 1 := by
  constructor
  · intro k n j p _ _
    change (1*n)*(1*n)*(D*(k*1*n+j)-D) ≤ n*(D*(k*(1*n-j+j)+j)*(1*n-j+j))
    rw [Int.sub_add_cancel,Int.one_mul,Int.mul_one]
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (show D*(k*n+j)-D ≤ D*(k*n+j) by unfold D S; omega) (Int.le_of_lt (Int.mul_pos p p)))
    rw [Int.mul_comm (D*_)]
    rw [Int.mul_assoc n n]
    exact Int.le_refl _
  intro k n q p _ _
  change n*(D*(k*(1-q+q)+q)*(1-q+q)) ≤ 1*1*(D*((k*1+q)*n)+D)
  simp only [Int.sub_add_cancel,Int.one_mul,Int.mul_one,← Int.mul_assoc]
  apply Int.le_trans _ (Int.le_add_of_nonneg_right (show 0 ≤ D by decide))
  exact (show n*D*(k+q)=D*(k+q)*n by ac_rfl) ▸ Int.le_refl _

theorem exampleFirst :
    ∃ (f : First rampSignal) (l h : Int), f.Round l h ∧ Passage (linear.trace l h) 0 1 ∧
      4 ≤ l ∧ h ≤ 6 := by
  have o := ode
  have s := start
  rw [← old] at o s
  exact certifiedFirst (w := early) (v := linear) accepted o s reads

#print axioms reads
#print axioms exampleFirst
end Delay.Sample
