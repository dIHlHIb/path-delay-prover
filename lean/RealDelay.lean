import ClockLimit
namespace Delay.Path

variable {p : Net} {x : Signal} {f : First x} {l h : Int}

theorem clockPos (v : p.valid = true) : 0 < p.m*parts := by
  simp only [Net.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  have z := v.1.1.2
  simp [List.contains_iff_mem] at z
  unfold parts
  omega

theorem limits (v : p.valid = true) (r : Rise p) {n : Int} (hn : 0 < n) :
    0 ≤ r.fs n ∧ r.fs n ≤ 30000*n := by
  simp only [Net.valid,inRange,Bool.and_eq_true,decide_eq_true_eq] at v
  have w := r.between n hn
  exact ⟨Int.le_trans (Int.mul_nonneg (by omega) (by omega)) w.1,
    Int.le_trans w.2 (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))⟩

def Converges (s : Int → Int) :=
  ∀ k : Int, 0 < k → ∃ N, 0 < N ∧ ∀ n m, N ≤ n → N ≤ m →
    k*(s n*(m*m)-s m*(n*n)) ≤ (n*n)*(m*m)

theorem clockCauchy (v : p.valid = true) (c : f.Round l h) (r : Rise p) :
    Converges (elapsed f r) := by
  let u := p.m*parts
  have pu : 0 < u := clockPos v
  let B := 40000+5*u
  have pb : 0 < B := by unfold B; omega
  intro k hk
  have pk := Int.mul_pos pb hk
  obtain ⟨M,pm,w⟩ := f.cauchy ((c.high h).mp (Int.le_refl _)) _ pk
  obtain ⟨N,pn,z⟩ := r.converges _ pk
  refine ⟨M+N,by omega,?_⟩
  intro n m hn hm
  have a : 0 < n := by omega
  have b : 0 < m := by omega
  have d := limits v r a
  have cap := Int.mul_le_mul_of_nonneg_right d.2 (Int.le_of_lt b)
  rw [Int.mul_assoc 30000] at cap
  have q := z m n (by omega) (by omega)
  rw [Int.mul_comm m n] at q
  have y := clockLip (Int.le_of_lt pu) (Int.le_of_lt (Int.mul_pos a b))
    (Int.mul_nonneg (f.nonneg _ a) (Int.le_of_lt b))
    (Int.mul_nonneg (f.nonneg _ b) (Int.le_of_lt a))
    (Int.mul_nonneg d.1 (Int.le_of_lt b)) cap pk
    (Int.le_of_lt (w n m (by omega) (by omega)))
    (Int.le_of_lt (z n m (by omega) (by omega))) (Int.le_of_lt q)
  rw [common u _ _ _ _ b,Int.mul_assoc B k] at y
  rw [show clock u (f.atGrid m*n) (n*m) (r.fs m*n) (n*m) = elapsed f r m*(n*n) by
    rw [Int.mul_comm n m,common u _ _ _ _ a]; rfl] at y
  rw [show n*n*(m*m)=n*m*(n*m) by ac_rfl]
  exact Int.le_of_mul_le_mul_left y pb

theorem approach (c : f.Round l h) (k : Int) (p : 0 < k) :
    ∃ N, 0 < N ∧ ∀ n, N ≤ n → k*(l*n-f.atGrid n) ≤ n := by
  have pk : 0 < 2*k := by omega
  obtain ⟨N,pn,z⟩ := f.cauchy ((c.high h).mp (Int.le_refl _)) _ pk
  obtain ⟨m,hm,pm,w⟩ := f.arbitrarily ((c.low l).mp (Int.le_refl _)) _ pk N
  refine ⟨N,pn,?_⟩
  intro n hn
  have a := z m n (by omega) hn
  have b := Int.mul_lt_mul_of_pos_right w (show 0 < n by omega)
  apply Int.le_of_mul_le_mul_right _ pm
  rw [Int.mul_assoc (2*k),Int.sub_mul,Int.mul_right_comm l m] at b
  rw [Int.mul_assoc k,Int.sub_mul]
  rw [Int.mul_comm n m]
  simp only [Int.mul_assoc 2 k,Int.mul_sub] at a b ⊢
  omega

#print axioms clockPos
#print axioms clockCauchy
#print axioms approach
end Delay.Path
