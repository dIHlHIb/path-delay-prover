import GridEuler
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow

variable {I : Type} {F : Field I} {l r a b c d e u v B K : R} {x y : Path I}
def CloseOn (l r : R) (x y : Path I) (d : R) :=
  ∀ t, In l r t → Near d (x t) (y t)

theorem contraction (g : Regular F B K) (h : Approx F l r x e) (j : Approx F l r y u)
    (pe : 0 ≤ e) (pu : 0 ≤ u) (_o : l ≤ r) {q : R} (pq : 0 ≤ q)
    (short : (r-l)*K ≤ q) (dt : r-l ≤ 1)
    {w : R} (p0 : 0 ≤ w) (initial : Near w (x l) (y l)) :
    0 ≤ d → w+e+u+q*d ≤ d → ∀ n, CloseOn l r x y (d+pw q n * ((B+e)+(B+u)+w)) := by
  intro pd base n
  induction n with
  | zero =>
    intro t p i
    have m := h.slow g l t ⟨refl _,p.1,p.2⟩ i
    have k := j.slow g l t ⟨refl _,p.1,p.2⟩ i
    have D := tr (lower p.2 (refl l)) dt
    have f := tr m (tr (mr D (add_nonneg g.bp pe)) (eqle (one_mul _)))
    have z := tr k (tr (mr D (add_nonneg g.bp pu)) (eqle (one_mul _)))
    exact tr (span (span f (initial i)) (reverse z)) (le_of pd (by rw [pw]; cring))
  | succ n ih =>
    intro t p i
    have qd := add_nonneg pd (mn (pw_nonneg pq n)
      (add_nonneg (add_nonneg (add_nonneg g.bp pe) (add_nonneg g.bp pu)) p0))
    have z : Seg l r l t := ⟨refl _,p.1,p.2⟩
    have m := compare g (h.restrict z) (j.restrict z) pe pu p.1 qd
      (fun s ps => ih s ⟨ps.1,tr ps.2 p.2⟩) i
    have s := lower p.2 (refl l)
    have v := tr (mr s g.kp) short
    have w1 := tr (mr (tr s dt) (add_nonneg pe pu)) (eqle (one_mul _))
    have w2 := mr v qd
    have n1 := tri m (initial i) (show x t i-y t i=_ by cring)
    refine tr n1 ?_
    rw [pw]
    exact lin2 (add_le_add w1 w2) base (by cring)

def CauchyAt (X : Nat → Path I) (a : R) :=
  ∀ ε : R, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m → Near ε (X n a) (X m a)
def Uniform (X : Nat → Path I) (l r : R) :=
  ∀ ε : R, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m → CloseOn l r (X n) (X m) ε

theorem localUniform (g : Regular F B K) {X : Nat → Path I}
    (h : ∀ n, Approx F l r (X n) (mesh n)) (o : l ≤ r) (dt : r-l ≤ 1)
    {q : R} (pq : 0 < q) (half : q+q=1) (short : (r-l)*K ≤ q)
    (first : CauchyAt X l) : Uniform X l r := by
  intro ε p
  obtain ⟨d,dp,hd⟩ := exists_half p
  obtain ⟨s,sp,hs⟩ := exists_half dp
  obtain ⟨w,wp,hw⟩ := exists_half sp
  obtain ⟨z,zp,hz⟩ := exists_half wp
  obtain ⟨A,a⟩ := first z zp
  obtain ⟨C,c⟩ := fine zp
  refine ⟨A+C,?_⟩
  intro n m hn hm t ht i
  have f := a n m (by omega) (by omega)
  have eq : q*d=s := by
    have E := lc half d (a := q*d+q*d) (b := d) (by cring)
    exact Fld.cancel (ne_of_gt (add_pos zero_lt_one (K := R) zero_le_one))
      (by rw [add_mul,add_mul,one_mul,one_mul,E,hs])
  have base : z+mesh n+mesh m+q*d ≤ d := by
    rw [eq]
    have e := add_le_add (add_le_add (refl z) (c n (by omega))) (c m (by omega))
    have w1 : z+z+z ≤ s := by
      rw [← hw,hz]
      exact add_le_add (refl w) (halfLE (nn zp) hz)
    rw [← hs]
    exact add_le_add (tr e w1) (refl _)
  let M := (B+mesh n)+(B+mesh m)+z
  obtain ⟨v,hv1,hv2⟩ := margin M dp
  have q1 : q < 1 := by rw [← half]; exact ltadd q pq
  obtain ⟨j,hj⟩ := pw_small (nn pq) q1 (show 0 < v from hv1)
  have m0 : 0 ≤ M := add_nonneg (add_nonneg (add_nonneg g.bp (nn (meshP n)))
    (add_nonneg g.bp (nn (meshP m)))) (nn zp)
  have y := contraction g (h n) (h m) (nn (meshP n)) (nn (meshP m)) o (nn pq)
    short dt (nn zp) f (nn dp) base j t ht i
  rw [← hd]
  exact tr y (add_le_add (refl d) (tr (mr (nn (hj j (by omega))) m0) hv2))

theorem uniform (g : Regular F B K) {X : Nat → Path I} (o : l ≤ r)
    (h : ∀ n, Approx F l r (X n) (mesh n)) (first : CauchyAt X l) : Uniform X l r := by
  refine subdivide (P := fun a b => CauchyAt X a → Uniform X a b) o ?_ ?_ first
  · obtain ⟨q,p,w⟩ := exists_half (zero_lt_one (K := R))
    obtain ⟨δ,z,t1,t2⟩ := exists_small K p
    exact ⟨δ,z,fun a b s k => localUniform g (fun n => (h n).restrict s) s.ord
      (tr k t1) p w (tr (mr k g.kp) (nn t2))⟩
  intro a b c ab _ f j i
  have H := f i
  have q : CauchyAt X b := by
    intro e p
    obtain ⟨N,z⟩ := H e p
    exact ⟨N,fun n m hn hm => z n m hn hm b ⟨ab.ord,refl b⟩⟩
  intro e p
  obtain ⟨A,u⟩ := H e p
  obtain ⟨D,w⟩ := j q e p
  refine ⟨A+D,?_⟩
  intro n m hn hm t ht
  rcases le_total t b with k|k
  · exact u n m (by omega) (by omega) t ⟨ht.1,k⟩
  exact w n m (by omega) (by omega) t ⟨k,ht.2⟩

theorem limitCurve {X : Nat → Path I} (h : Uniform X l r) :
    ∃ x : Path I, ∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → CloseOn l r (X n) x ε := by
  classical
  have cv (t : R) (i : I) : ∃ v, In l r t → Lim (fun n => X n t i) v := by
    by_cases a : In l r t
    · suffices Cau (fun n => X n t i) from
        let z := Real.complete _ this
        ⟨z.choose,fun _ => z.choose_spec⟩
      intro e p
      obtain ⟨d,q,w⟩ := exists_half p
      obtain ⟨N,u⟩ := h d q
      refine ⟨N,fun n m hn hm => lt_of_le_of_lt (u n m hn hm t a i) ?_⟩
      rw [← w]
      exact ltadd _ q
    exact ⟨0,fun g => absurd g a⟩
  refine ⟨fun t i => (cv t i).choose,?_⟩
  intro ε p
  obtain ⟨d,q,w⟩ := exists_half p
  obtain ⟨N,u⟩ := h d q
  refine ⟨N,?_⟩
  intro n hn t ht i
  obtain ⟨M,v⟩ := (cv t i).choose_spec ht d q
  rw [← w]
  exact span (u n (N+M) hn (by omega) t ht i) (nn (v _ (by omega)))

theorem subEq (h : a-b=0) : a=b := lc h 1 (by cring)

theorem existsIntegral (g : Regular F B K) (o : l ≤ r) (X : Vec I) :
    ∃ x : Path I, x l = X ∧ Approx F l r x 0 := by
  let make := fun n => polygon g o (meshP n) X
  let Y := fun n => (make n).choose
  have H (n) : Y n l = X := (make n).choose_spec.1
  have A (n) : Approx F l r (Y n) (mesh n) := (make n).choose_spec.2
  have f : CauchyAt Y l := by
    intro e p
    exact ⟨0,fun n m _ _ i => by rw [H,H,az]; exact nn p⟩
  obtain ⟨x,cv⟩ := limitCurve (uniform g o A f)
  refine ⟨x,funext fun i => ?_,?_⟩
  · apply subEq
    apply absZ
    apply shrink
    intro e p
    obtain ⟨n,h⟩ := cv e p
    have q := h n (by omega) l ⟨refl _,o⟩ i
    rw [H] at q
    rw [zero_add]
    exact reverse q
  intro i a b z c D test
  apply shrink
  intro e pe
  obtain ⟨d,p,t⟩ := margin (1+1+(b-a)*(K+1)) pe
  obtain ⟨N,v⟩ := cv d p
  obtain ⟨M,m⟩ := fine p
  let n := N+M
  have w := v n (by unfold n; omega)
  have q := A n i a b z c (K*d+D) (by
    intro t ht
    exact span (g.lipschitz (nn p) (w t (z.atPoint ht)) i) (test t ht))
  have k := tr q (ml (sub_nonneg z.ord) (add_le_add (refl _) (m n (by unfold n; omega))))
  refine tr (tri (tri (reverse (w b z.right i)) (w a z.left i) rfl) k (by cring)) ?_
  exact lin t (by cring)

#print axioms uniform
#print axioms existsIntegral
end Flow
