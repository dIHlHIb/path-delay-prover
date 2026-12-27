import Rounding
namespace Delay.First
variable {x : Signal} (f : First x)

theorem cauchy {U : Int} (p : f.Upper U) (k : Int) (hk : 0 < k) :
    ∃ N, 0 < N ∧ ∀ n m : Int, N ≤ n → N ≤ m →
      k*(f.atGrid n*m-f.atGrid m*n) < n*m := by
  let P := fun j : Int => ∃ r : Int, 0 < r ∧ j*r ≤ k*f.atGrid r
  have z : P 0 := ⟨1,by decide,by rw [Int.zero_mul]; exact Int.mul_nonneg (by omega) (f.nonneg 1 (by decide))⟩
  have bd (j : Int) (a : P j) : j ≤ ((k*U).toNat:Int) := by
    obtain ⟨r,hr,v⟩ := a
    have g := Int.mul_le_mul_of_nonneg_left (p r hr) (Int.le_of_lt hk)
    rw [← Int.mul_assoc] at g
    have := Int.le_of_mul_le_mul_right (Int.le_trans v g) hr
    omega
  obtain ⟨j,_,⟨r,hr,w⟩,e⟩ := boundedMax P z (k*U).toNat
  have top (n : Int) (hn : 0 < n) : k*f.atGrid n < (j+1)*n := by
    apply Int.lt_of_not_ge
    intro g
    have a : P (j+1) := ⟨n,hn,g⟩
    have := e _ a (bd _ a)
    omega
  refine ⟨2*r,by omega,?_⟩
  intro n m hn hm
  have a := Int.mul_lt_mul_of_pos_right (top n (by omega)) (show 0 < m by omega)
  have b := Int.mul_le_mul_of_nonneg_right w (show 0 ≤ m by omega)
  have c := Int.mul_le_mul_of_nonneg_left (f.later hr hm) (Int.le_of_lt hk)
  rw [Int.mul_right_comm j r m,Int.mul_assoc k] at b
  rw [← Int.mul_assoc k (f.atGrid m)] at c
  have d := Int.le_of_mul_le_mul_right (Int.le_trans b c) hr
  have l := Int.mul_le_mul_of_nonneg_right d (show 0 ≤ n by omega)
  rw [Int.mul_assoc,Int.mul_assoc,Int.add_mul,Int.one_mul] at a
  rw [Int.mul_assoc,Int.mul_comm m n,Int.mul_assoc k] at l
  rw [Int.mul_sub]
  omega

-- Approach to or above half supply, with no sign change required.
def Reaches (x : Signal) (t : Int → Int) :=
  ∀ k : Int, 0 < k → ∃ N, ∀ m, N ≤ m → 0 ≤ t m ∧ k*(m*half-x.val m (t m)) ≤ m

theorem reaches : Reaches x f.atGrid := by
  intro k hk
  refine ⟨k*(2*x.B)+1,?_⟩
  intro m hm
  have p : 0 < m := by have := Int.mul_pos hk (show 0 < 2*x.B by have := x.pos; omega); omega
  have g := (f.contact m p).1
  exact ⟨f.nonneg m p,Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (show m*half-x.val m (f.atGrid m) ≤ 2*x.B by omega) (Int.le_of_lt hk)) (by omega)⟩

theorem noEarlier {t : Int → Int} (hit : Reaches x t) (n : Int) (hn : 0 < n) :
    ∃ N, ∀ m, N ≤ m → f.atGrid n*m ≤ t m*n := by
  obtain ⟨N,h⟩ := hit n hn
  refine ⟨max N (2*n),?_⟩
  intro m hm
  obtain ⟨a,b⟩ := h m (by omega)
  have pm : 0 < m := by omega
  let j := t m*n/m
  have u : 0 ≤ j := Int.ediv_nonneg (Int.mul_nonneg a (Int.le_of_lt hn)) (Int.le_of_lt pm)
  have l : j*m ≤ t m*n ∧ t m*n < (j+1)*m := by
    have := Int.emod_add_ediv (t m*n) m
    have := Int.emod_nonneg (t m*n) (Int.ne_of_gt pm)
    have := Int.emod_lt_of_pos (t m*n) pm
    unfold j
    rw [Int.add_mul,Int.one_mul,Int.mul_comm _ m]
    omega
  have w := (x.agree n m (t := j) (j := t m) hn (by omega) u a l.1 l.2).2
  have e : x.touch n j := by
    unfold Signal.touch
    apply Int.le_of_mul_le_mul_left _ pm
    rw [Int.mul_add,Int.mul_left_comm m 2,Int.mul_comm m x.B]
    rw [Int.mul_sub,Int.mul_left_comm n m] at b
    have g := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x.B by have := x.pos; omega) (Int.le_of_lt pm)
    rw [Int.one_mul] at g
    omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (f.least n j hn u e) (Int.le_of_lt pm)) l.1

#print axioms cauchy
#print axioms reaches
#print axioms noEarlier
end Delay.First
