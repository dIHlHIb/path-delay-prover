import Prefix
namespace Delay

-- Read coordinates globally to make both sides of a join coincide.
structure Values where
  low : Nat → Int → Int → Int
  high : Nat → Int → Int → Int

def Values.trace (v : Values) (l h : Int) : Trace :=
  ⟨fun k i a b => v.low i (k*(a+b)+b) (a+b),
   fun k i a b => v.high i (k*(a+b)+b) (a+b),l,h⟩

theorem joined (v : Values) (l h : Int) : Joined (v.trace l h) := by
  intro k i
  simp [Values.trace]

-- At resolution n > 0 there are n samples per event tick. Readings
-- are scaled by n, on top of the voltage scale S of the controls.
structure Signal where
  val : Int → Int → Int
  B : Int
  pos : 0 < B
  zero : ∀ n, 0 < n → val n 0 = 0
  step : ∀ n t, 0 < n → 0 ≤ t →
    -B ≤ val n (t+1)-val n t ∧ val n (t+1)-val n t ≤ B
  agree : ∀ n m t j, 0 < n → 2*n ≤ m → 0 ≤ t → 0 ≤ j →
    t*m ≤ j*n → j*n < (t+1)*m →
    -(B*m) ≤ n*val m j-m*val n t ∧ n*val m j-m*val n t ≤ B*m

-- The floor and ceiling bounds are read with the scale of Curve.eval.
-- At aligned times the sampling error in voltage is at most B/(n*S).
structure Reads (x : Signal) (v : Values) (i : Nat) (r : Int) : Prop where
  upper : ∀ (k : Nat) (n j : Int), 0 < n → 0 ≤ j → j ≤ r*n →
    (r*n)*(r*n)*(x.val n (k*r*n+j)-x.B) ≤ n*(v.trace 0 0).ceil k i (r*n-j) j
  lower : ∀ (k : Nat) (n q : Int), 0 < n → 0 ≤ q → q ≤ r →
    n*(v.trace 0 0).floor k i (r-q) q ≤ r*r*(x.val n ((k*r+q)*n)+x.B)

namespace Signal
variable (x : Signal)
def touch (n j : Int) := n*half ≤ x.val n j+2*x.B

theorem before {n m t j : Int} (p : 0 < n) (h : 2*n ≤ m) (a : 0 ≤ t) (b : 0 ≤ j)
    (l : t*m ≤ j*n) (u : j*n < (t+1)*m) (z : x.touch m j) : x.touch n t := by
  have w := (x.agree n m t j p h a b l u).2
  have d := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt x.pos)
  unfold touch at *
  have c := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt p)
  rw [Int.mul_left_comm n m,Int.mul_add,Int.mul_left_comm n 2,Int.mul_comm n x.B] at c
  rw [Int.mul_left_comm x.B 2] at d
  apply Int.le_of_mul_le_mul_left _ (show 0 < m by omega)
  rw [Int.mul_add,Int.mul_left_comm m 2,Int.mul_comm m x.B]
  omega

theorem earliest {n u : Int} (a : 0 ≤ u) (e : x.touch n u) :
    ∃ t, 0 ≤ t ∧ t ≤ u ∧ x.touch n t ∧ ∀ j, 0 ≤ j → x.touch n j → t ≤ j := by
  suffices aux : ∀ k : Nat, ∀ w : Int, 0 ≤ w → w ≤ k → x.touch n w →
      ∃ t, 0 ≤ t ∧ t ≤ w ∧ x.touch n t ∧ ∀ j, 0 ≤ j → x.touch n j → t ≤ j from
    aux u.toNat u a (by omega) e
  intro k
  induction k with
  | zero => intro w h b d; exact ⟨w,h,by omega,d,by intros; omega⟩
  | succ k ih =>
    intro w h b d
    by_cases g : ∃ j, 0 ≤ j ∧ x.touch n j ∧ j < w
    · obtain ⟨j,hj,z,l⟩ := g
      obtain ⟨t,f,i,r,s⟩ := ih j hj (by omega) z
      exact ⟨t,f,by omega,r,s⟩
    exact ⟨w,h,by omega,d,fun j a b => Int.le_of_not_gt (fun p => g ⟨j,a,b,p⟩)⟩
end Signal
#print axioms joined
#print axioms Signal.before
#print axioms Signal.earliest
end Delay
