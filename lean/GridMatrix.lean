import GridFunctions
/- The positive off-diagonals include the connection to a known first input. -/
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow
structure Chain where
  n : Nat
  C : Nat → R
  c : Nat → R
  links : ∀ i, 0 ≤ c i
  last : c (n+1)=0
  dom : ∀ i, 1 ≤ i → i ≤ n → c i+c (i+1) < C i
namespace Chain
variable (p : Chain)

def pivot : Nat → R
  | 0 => 1
  | j+1 => p.C (p.n-j) - p.c (p.n-j+1) * p.c (p.n-j+1) * inv (pivot j)

theorem above (j : Nat) (w : j ≤ p.n) : p.c (p.n-j+1) < p.pivot j := by
  induction j with
  | zero => rw [Nat.sub_zero,p.last,pivot]; exact zero_lt_one
  | succ j ih =>
    have q := ih (by omega)
    have t := p.dom (p.n-j) (by omega) (by omega)
    have a := p.links (p.n-j+1)
    have g := lt_of_le_of_lt a q
    have k := mr (ml a (nn q)) (nz g)
    rw [mul_assoc _ (p.pivot j),invE g,mul_one] at k
    rw [pivot,show p.n-(j+1)+1=p.n-j by omega]
    exact lt_of_lt_of_le (lt_of (sub_pos t)
      (b := p.C (p.n-j)-p.c (p.n-j+1)) (by cring)) (lower (refl _) k)
theorem positive (j : Nat) (w : j ≤ p.n) : 0 < p.pivot j :=
  lt_of_le_of_lt (p.links _) (p.above j w)

def right (H : Nat → R) : Nat → R
  | 0 => 0
  | j+1 => (H (p.n-j)-p.c (p.n-j+1)*right H j) * inv (p.pivot (j+1))

def solve (H : Nat → R) (u : R) : Nat → R
  | 0 => u
  | i+1 => p.right H (p.n-i) - p.c (i+1)*solve H u i*inv (p.pivot (p.n-i))

theorem stop (H : Nat → R) (u : R) : p.solve H u (p.n+1) = 0 := by
  rw [solve,p.last,Nat.sub_self,right]
  cring

theorem row (H : Nat → R) (u : R) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ p.n) :
    p.c i*p.solve H u (i-1)+p.C i*p.solve H u i+p.c (i+1)*p.solve H u (i+1)=H i := by
  have eq : p.solve H u i = p.right H (p.n-i+1) -
      p.c i*p.solve H u (i-1)*inv (p.pivot (p.n-i+1)) := by
    cases i with
    | zero => omega
    | succ j =>
      rw [solve,show p.n-(j+1)+1=p.n-j by omega,Nat.add_sub_cancel]
  have m : p.pivot (p.n-i+1)*p.solve H u i =
      H i-p.c (i+1)*p.right H (p.n-i)-p.c i*p.solve H u (i-1) := by
    rw [eq,right,show p.n-(p.n-i)=i by omega]
    exact lc (invE (p.positive (p.n-i+1) (by omega)))
      (H i-p.c (i+1)*p.right H (p.n-i)-p.c i*p.solve H u (i-1)) (by cring)
  rw [pivot,show p.n-(p.n-i)=i by omega] at m
  rw [solve]
  exact lc m 1 (by cring)

variable {I : Type} {H : Nat → Vec I → R} {U : Vec I → R}
theorem rightGood (h : ∀ i, Good (H i)) (j : Nat) :
    Good (fun x => p.right (fun i => H i x) j) := by
  induction j with
  | zero => exact constant 0
  | succ j ih =>
    simp only [right]
    exact ((h _).sub ((constant _).mul ih)).mul (constant _)

theorem solveGood (h : ∀ i, Good (H i)) (g : Good U) (i : Nat) :
    Good (fun x => p.solve (fun i => H i x) (U x) i) := by
  induction i with
  | zero => exact g
  | succ i ih =>
    simp only [solve]
    exact (p.rightGood h _).sub (((constant _).mul ih).mul (constant _))

#print axioms row
#print axioms solveGood
end Chain
end Flow
