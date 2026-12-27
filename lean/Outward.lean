import Intervals
namespace Delay.Path

def linear (l r : Int) (v : Edge) := l*v.1+r*v.2

variable {d : Edge} {D N l r : Int}

theorem solvePoint (p : 0 < d.1) (h : d.1 ≤ d.2) (n : 0 ≤ N)
    (bound : Within d D N) (v : Int) :
    N*(S*v) ≤ D*solve d v := by
  rw [Int.mul_comm S v]
  unfold solve
  split
  · rename_i a
    have w := rounded (a := v*S) p
    have z : 0 ≤ up (v*S) d.1 := by
      apply Int.le_of_mul_le_mul_right _ p
      rw [Int.zero_mul]
      exact Int.le_trans (Int.mul_nonneg (by omega) (by decide)) w
    have b := Int.mul_le_mul_of_nonneg_left w n
    rw [Int.mul_comm (up _ _) d.1,← Int.mul_assoc N d.1,Int.mul_comm N d.1] at b
    exact Int.le_trans b (Int.mul_le_mul_of_nonneg_right bound.1 z)
  rename_i a
  have w := rounded (a := v*S) (show 0 < d.2 by omega)
  have z : up (v*S) d.2 ≤ 0 := by
    have := Int.ediv_nonneg (show 0 ≤ -(v*S) by unfold S; omega) (show 0 ≤ d.2 by omega)
    unfold up; omega
  have b := Int.mul_le_mul_of_nonneg_left w n
  rw [Int.mul_comm (up _ _) d.2,← Int.mul_assoc N d.2,Int.mul_comm N d.2] at b
  exact Int.le_trans b (Int.mul_le_mul_of_nonpos_right bound.2 z)

theorem linearComp (pl : 0 ≤ l) (pr : 0 ≤ r) {A B : Int} {f : Int → Int}
    (z : ∀ x, A*x ≤ B*f x) (v : Edge) :
    A*linear l r v ≤ B*linear l r (mapE f v) := by
  have q := Int.mul_le_mul_of_nonneg_left (z v.1) pl
  have t := Int.mul_le_mul_of_nonneg_left (z v.2) pr
  rw [Int.mul_left_comm,Int.mul_left_comm l B] at q
  rw [Int.mul_left_comm,Int.mul_left_comm r B] at t
  unfold linear mapE
  rw [Int.mul_add,Int.mul_add]
  exact Int.add_le_add q t

theorem solveLine (p : 0 < d.1) (h : d.1 ≤ d.2) (n : 0 ≤ N) (bound : Within d D N)
    (pl : 0 ≤ l) (pr : 0 ≤ r) (v : Edge) :
    N*S*linear l r v ≤ D*linear l r (mapE (solve d) v) :=
  linearComp pl pr (fun x => by rw [Int.mul_assoc]; exact solvePoint p h n bound x) v

theorem timesPoint (n : 0 ≤ N) (bound : Within d D N) (v : Int) :
    D*v ≤ N*S*times d v := by
  let k := if v < 0 then d.1 else d.2
  have h : D*v ≤ k*N*v := by
    unfold k
    split
    · exact Int.mul_le_mul_of_nonpos_right bound.1 (by omega)
    exact Int.mul_le_mul_of_nonneg_right bound.2 (by omega)
  have z := Int.mul_le_mul_of_nonneg_left (rounded (a := v*k) (by decide : 0 < S)) n
  rw [Int.mul_comm v k,← Int.mul_assoc N k,Int.mul_comm N k,Int.mul_comm _ S,
    ← Int.mul_assoc N S] at z
  unfold times dot
  rw [Int.mul_comm v]
  exact Int.le_trans h z

theorem timesLine (n : 0 ≤ N) (bound : Within d D N)
    (pl : 0 ≤ l) (pr : 0 ≤ r) (v : Edge) :
    D*linear l r v ≤ N*S*linear l r (mapE (times d) v) :=
  linearComp pl pr (timesPoint n bound) v

theorem plusLine (pl : 0 ≤ l) (pr : 0 ≤ r) (x y : Edge) (c : Int) :
    S*linear l r x+c*linear l r y ≤ S*linear l r (plus x y c) := by
  have w := linearComp (A := c) (B := S) (f := dot c) pl pr (fun v => by
    rw [Int.mul_comm S]
    exact rounded (by decide)) y
  rw [show linear l r (plus x y c)=linear l r x+linear l r (mapE (dot c) y) by
    simp only [linear,plus,mapE,Int.mul_add]; omega,Int.mul_add S]
  omega

#print axioms solveLine
#print axioms timesLine
#print axioms plusLine
end Delay.Path
