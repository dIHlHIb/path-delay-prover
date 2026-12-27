import Moving
namespace Delay.Path

def Cauchy (s : Int → Int) :=
  ∀ k : Int, 0 < k → ∃ N, 0 < N ∧ ∀ n m, N ≤ n → N ≤ m →
    k*(s n*m-s m*n) < n*m

structure Rise (p : Net) where
  fs : Int → Int
  between : ∀ n, 0 < n → p.duration.1*n ≤ fs n ∧ fs n ≤ p.duration.2*n
  converges : Cauchy fs

def elapsed {x : Signal} {p : Net} (f : First x) (r : Rise p) (n : Int) :=
  clock (p.m*parts) (f.atGrid n) n (r.fs n) n

theorem common (u t r n m : Int) (p : 0 < m) :
    clock u (t*m) (n*m) (r*m) (n*m) = clock u t n r n*(m*m) := by
  have l : min (t*m) (10*u*(n*m)) = min t (10*u*n)*m := by
    rw [← Int.mul_assoc]
    by_cases e : t ≤ 10*u*n
    · rw [Int.min_eq_left e,Int.min_eq_left (Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt p))]
    have h : 10*u*n ≤ t := by omega
    rw [Int.min_eq_right h,Int.min_eq_right (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p))]
  have h : max 0 (t*m-10*u*(n*m)) = max 0 (t-10*u*n)*m := by
    rw [← Int.mul_assoc (10*u),← Int.sub_mul]
    by_cases e : 0 ≤ t-10*u*n
    · rw [Int.max_eq_right e,Int.max_eq_right (Int.mul_nonneg e (Int.le_of_lt p))]
    have g := Int.mul_le_mul_of_nonneg_right (show t-10*u*n ≤ 0 by omega) (Int.le_of_lt p)
    rw [Int.zero_mul] at g
    rw [Int.max_eq_left g,Int.max_eq_left (show t-10*u*n ≤ 0 by omega),Int.zero_mul]
  unfold clock
  rw [l,h,← Int.mul_assoc (5*u),← Int.sub_mul,Int.add_mul]
  congr 1 <;> ac_rfl

theorem productLip {a b c d K E F G : Int} (_p : 0 < K)
    (z : 0 ≤ c) (h : c ≤ G) (l : -F ≤ b) (u : b ≤ F)
    (ge : 0 ≤ E) (r : K*(a-b) ≤ E)
    (s : K*(c-d) ≤ E) (t : K*(d-c) ≤ E) :
    K*(a*c-b*d) ≤ E*G+E*F := by
  have m := Int.mul_le_mul r h z ge
  have n : K*(c-d)*b ≤ E*F := by
    by_cases j : 0 ≤ b
    · exact Int.mul_le_mul s u j ge
    have w := Int.mul_le_mul t (show -b ≤ F by omega) (by omega) ge
    rw [← Int.neg_sub c d,Int.mul_neg K,Int.neg_mul,Int.mul_neg,Int.neg_neg] at w
    exact w
  rw [Int.mul_assoc,Int.sub_mul] at m n
  rw [Int.mul_comm c b,Int.mul_comm d b] at n
  simp only [Int.mul_sub] at m n ⊢
  omega

theorem clockLip {u q k x y r s : Int} (pu : 0 ≤ u) (pq : 0 ≤ q)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (cap : r ≤ 30000*q) (pk : 0 < k)
    (dt : k*(x-y) ≤ q) (dr : k*(r-s) ≤ q) (ds : k*(s-r) ≤ q) :
    k*(clock u x q r q-clock u y q s q) ≤ (40000+5*u)*(q*q) := by
  have h := Int.mul_nonneg pu pq
  have up : k*(min x (10*u*q)-min y (10*u*q)) ≤ q ∧
      k*(max 0 (x-10*u*q)-max 0 (y-10*u*q)) ≤ q := by
    by_cases e : x ≤ y
    · exact ⟨Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) pq,
        Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) pq⟩
    exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) dt,
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) dt⟩
  have l : -(5*u*q) ≤ min y (10*u*q)-5*u*q ∧ min y (10*u*q)-5*u*q ≤ 5*u*q := by
    simp only [Int.mul_assoc]; omega
  have z := productLip (a := min x (10*u*q)-5*u*q) pk hr cap l.1 l.2 pq
    (by rw [show min x (10*u*q)-5*u*q-(min y (10*u*q)-5*u*q)=
      min x (10*u*q)-min y (10*u*q) by omega]; exact up.1) dr ds
  have j := Int.mul_le_mul_of_nonneg_right up.2 (show 0 ≤ 10000*q by omega)
  rw [Int.mul_assoc,Int.sub_mul,Int.mul_comm q (10000*q),Int.mul_assoc 10000] at j
  rw [Int.mul_comm q (30000*q),Int.mul_assoc 30000,Int.mul_comm q (5*u*q),Int.mul_assoc (5*u)] at z
  simp only [clock,Int.mul_sub k,Int.mul_add k,Int.add_mul] at j z ⊢
  omega

#print axioms common
#print axioms productLip
#print axioms clockLip
end Delay.Path
