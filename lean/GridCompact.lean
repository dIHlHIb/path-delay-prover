import GridChoice
import GridDigits
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow
variable {a b : R} {s t : Nat → R}
theorem approxDigit (x : R) (n : Nat) : abs (sample x n-x) ≤ mesh n := by
  have w := nn (meshP n)
  obtain ⟨l,h⟩ := floorSpec (Z (den n)*x)
  have L := mr l w
  have U := mr (nn h) w
  have E : Z (den n)*x*mesh n=x := lc (meshE n) x (by cring)
  rw [E] at L U
  exact bound (lin2 L w (by unfold sample digit; cring)) (lin U (by unfold sample digit; cring))

theorem compact (h : ∀ n, In 0 1 (t n)) :
    ∃ (u : Nat → Nat) (r : R), (∀ n, n ≤ u n) ∧ In 0 1 r ∧ Lim (t ∘ u) r := by
  let d (j n : Nat) := (digit (t n) j).toNat
  obtain ⟨u,z,w⟩ := GridChoice.diagonal d (fun j => (den j).toNat) (by
    intro j n
    dsimp only [d]; have := digitRange (h n) j; omega)
  have c : Cau (t ∘ u) := by
    intro e p
    obtain ⟨v,q,f⟩ := exists_half p
    obtain ⟨a,g,m⟩ := exists_half q
    obtain ⟨j,y⟩ := fine g
    refine ⟨j+1,?_⟩
    intro k l h1 h2
    have eq : sample (t (u k)) j=sample (t (u l)) j := by
      have s := w j k l (by omega) (by omega)
      unfold d at s
      have := digitRange (h (u k)) j
      have := digitRange (h (u l)) j
      unfold sample; rw [show digit (t (u k)) j=digit (t (u l)) j by omega]
    have a1 := reverse (approxDigit (t (u k)) j)
    rw [eq] at a1
    have z1 := tr (span a1 (approxDigit (t (u l)) j)) (add_le_add (y j (by omega)) (y j (by omega)))
    rw [m] at z1
    rw [← f]
    exact lt_of_le_of_lt z1 (ltadd _ q)
  obtain ⟨r,g⟩ := Real.complete _ c
  exact ⟨u,r,z,⟨limLe (limC _) g (fun n => (h _).1),limLe g (limC _) (fun n => (h _).2)⟩,g⟩

theorem eventuallyLe (g : Lim s a) (h : Lim t b) (w : ∃ N, ∀ n, N ≤ n → s n ≤ t n) : a ≤ b := by
  obtain ⟨N,hN⟩ := w
  have shift {u : Nat → R} {c : R} (v : Lim u c) : Lim (fun n => u (n+N)) c := by
    intro e p
    obtain ⟨l,m⟩ := v e p
    exact ⟨l,fun n hn => m _ (by omega)⟩
  exact limLe (shift g) (shift h) (fun _ => hN _ (by omega))

theorem squeeze (h : Lim t 0) (m : ∀ n, abs (s n-a) ≤ t n) : Lim s a := by
  intro e p
  obtain ⟨N,g⟩ := h e p
  refine ⟨N,fun n hn => lt_of_le_of_lt (m n) ?_⟩
  have w := abs_lt_left (g n hn)
  rwa [sub0] at w

theorem reciprocal {d : Nat → Int} (big : ∀ n, den n ≤ d n) :
    Lim (fun n => inv (Z (d n))) 0 := by
  intro e p
  obtain ⟨v,q,z⟩ := exists_half p
  obtain ⟨N,g⟩ := fine q
  refine ⟨N,?_⟩
  intro n hn
  have w := zp (Int.lt_of_lt_of_le (denP n) (big n))
  rw [sub0, absP (nz w),← z]
  refine lt_of_le_of_lt (tr ?_ (g n hn)) (ltadd _ q)
  apply cut w
  rw [invE w]
  exact tr (eqle (meshE n).symm) (mr (zle (big n)) (nn (meshP n)))

-- Derive continuity and convergence of short secants directly from
-- the integral tests. The left endpoint may vary with the mesh.
variable {I : Type} {F : Field I} {B K : R} {x : Path I}
theorem limSlow (m : Slow 0 1 x B) (g : Lim t a) (p : In 0 1 a)
    (w : ∀ n, In 0 1 (t n)) (i : I) :
    Lim (fun n => x (t n) i) (x a i) := by
  intro e pe
  obtain ⟨v,q,_,h⟩ := exists_small B pe
  obtain ⟨N,y⟩ := g v q
  refine ⟨N,?_⟩
  intro n hn
  have step (s r : R) (z : Seg 0 1 s r) (u : abs (r-s) < v) :
      abs (x r i-x s i) < e := by
    have k := m s r z i
    rcases le_total 0 B with l|l
    · exact lt_of_le_of_lt (tr k (mr (nn (abs_lt_left u)) l)) h
    exact lt_of_le_of_lt (tr k (lin (mn (sub_nonneg z.ord) (neg_nonneg l)) (by cring))) pe
  rcases le_total a (t n) with l|l
  · exact step a _ ⟨p.1,l,(w _).2⟩ (y n hn)
  rw [abs_sub_comm]
  exact step _ a ⟨(w _).1,l,p.2⟩ (by rw [abs_sub_comm]; exact y n hn)

theorem limSecant {d : Nat → Int}
    (g : Regular F B K) (h : Approx F 0 1 x 0)
    (c : Lim t a) (p : In 0 1 a) (w : ∀ n, Seg 0 1 (t n) (s n))
    (big : ∀ n, den n ≤ d n) (step : ∀ n, Z (d n)*(s n-t n)=1) (i : I) :
    Lim (fun n => Z (d n)*(x (s n) i-x (t n) i)) (F (x a) i) := by
  have slow : Slow 0 1 x B := by simpa only [add_zero] using h.slow g
  have time := reciprocal big
  have add := time.add c
  rw [zero_add] at add
  have diff : (fun n => inv (Z (d n))+t n)=s := by
    funext n
    apply Fld.cancel (ne_of_gt (zp (Int.lt_of_lt_of_le (denP n) (big n))))
    rw [mul_add,invE (zp (Int.lt_of_lt_of_le (denP n) (big n)))]
    exact lc (step n) (-1) (by cring)
  rw [diff] at add
  intro e pe
  obtain ⟨v,q,_,y⟩ := exists_small (K*B) pe
  obtain ⟨N,j⟩ := c v q
  obtain ⟨M,l⟩ := add v q
  refine ⟨N+M,?_⟩
  intro n hn
  have z := w n
  have o := zp (Int.lt_of_lt_of_le (denP n) (big n))
  have m := h i _ _ z (F (x a) i) (K*(v*B)) (by
    intro r R1
    apply g.lipschitz (mn (nn q) g.bp)
    intro b
    have r1 := z.atPoint R1
    rcases le_total a r with u|u
    · exact tr (slow _ _ ⟨p.1,u,r1.2⟩ b)
        (mr (tr (Flow.lower R1.2 (refl _)) (nn (abs_lt_left (l n (by omega))))) g.bp)
    apply reverse
    exact tr (slow _ _ ⟨r1.1,u,p.2⟩ b)
      (mr (tr (Flow.lower (refl _) R1.1) (lin (nn (abs_lt_right (j n (by omega)))) (by cring))) g.bp))
  dsimp only at m
  rw [add_zero] at m
  have L := ml (nn o) m
  rw [← absP (nn o),← abs_mul,absP (nn o),← mul_assoc,step,one_mul] at L
  rw [show Z (d n)*(x (s n) i-x (t n) i-(s n-t n)*F (x a) i) =
    Z (d n)*(x (s n) i-x (t n) i)-F (x a) i by exact lc (step n) (-F (x a) i) (by cring)] at L
  exact lt_of_le_of_lt L (lt_of (sub_pos y) (by cring))

#print axioms compact
#print axioms limSecant
end Flow
