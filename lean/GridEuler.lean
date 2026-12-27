import GridBase
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow
variable {I : Type}

abbrev Vec (I : Type) := I → R
abbrev Field (I : Type) := Vec I → Vec I
abbrev Path (I : Type) := R → Vec I

def Near (d : R) (x y : Vec I) : Prop := ∀ i, abs (x i - y i) ≤ d
structure Regular (F : Field I) (B K : R) : Prop where
  bp : 0 ≤ B
  kp : 0 ≤ K
  size : ∀ x i, abs (F x i) ≤ B
  lipschitz : ∀ {d x y}, 0 ≤ d → Near d x y → Near (K*d) (F x) (F y)

-- Integral bounds on every subinterval. Test against any constant, in
-- each coordinate separately. The error e is per unit time.
def Primitive (l r : R) (f x : R → R) (e : R) :=
  ∀ a b, Seg l r a b → ∀ z D : R, (∀ t, In a b t → abs (f t-z) ≤ D) →
    abs (x b-x a-(b-a)*z) ≤ (b-a)*(D+e)

def Approx (F : Field I) (l r : R) (x : Path I) (e : R) :=
  ∀ i, Primitive l r (fun t => F (x t) i) (fun t => x t i) e

def Slow (l r : R) (x : Path I) (B : R) :=
  ∀ a b, Seg l r a b → Near ((b-a)*B) (x b) (x a)

variable {F : Field I} {l r a b c d e u v B K : R} {x y : Path I}

theorem Approx.slow (h : Approx F l r x e) (g : Regular F B K) : Slow l r x (B+e) := by
  intro a b w i
  have q := h i a b w 0 B (by intro t _; rw [sub0]; exact g.size _ _)
  simpa only [mul_zero, sub0] using q

theorem Approx.restrict (h : Approx F l r x e) (w : Seg l r a b) : Approx F a b x e :=
  fun i s t q => h i s t (w.trans q)

theorem Approx.change (h : Approx F l r x e)
    (w : ∀ t, In l r t → x t = y t) : Approx F l r y e := by
  intro i a b g z D f
  dsimp only at *
  rw [← w a g.left,← w b g.right]
  apply h i a b g z D
  intro t p
  dsimp only
  rw [w t (g.atPoint p)]
  exact f _ p

theorem combine {s t j z D L M : R}
    (h : abs (t-s-L*z) ≤ L*D) (g : abs (j-t-M*z) ≤ M*D) :
    abs (j-s-(L+M)*z) ≤ (L+M)*D := by
  rw [add_mul L M D]
  exact tri h g (by cring)

theorem Approx.join (h : Approx F l c x e) (g : Approx F c r x e) :
    Approx F l r x e := by
  intro i a b w z D f
  rcases le_total b c with p|p
  · exact h i a b ⟨w.lo,w.ord,p⟩ z D f
  rcases le_total c a with q|q
  · exact g i a b ⟨q,w.ord,w.hi⟩ z D f
  have L := h i a c ⟨w.lo,q,refl _⟩ z D (fun t m => f t ⟨m.1,tr m.2 p⟩)
  have H := g i c b ⟨refl _,p,w.hi⟩ z D (fun t m => f t ⟨tr q m.1,m.2⟩)
  rw [show b-a=(c-a)+(b-c) by cring]
  exact combine L H

def shoot (F : Field I) (l : R) (X : Vec I) (t : R) : Vec I :=
  fun i => X i + (t-l)*F X i

theorem straight (g : Regular F B K) (X : Vec I) (size : (r-l)*(B*K) ≤ e) :
    Approx F l r (shoot F l X) e := by
  intro i a b q z D h
  have v := sub_nonneg q.lo
  have close : Near ((a-l)*B) (shoot F l X a) X := by
    intro j
    unfold shoot
    rw [show X j + (a-l)*F X j - X j = (a-l)*F X j by cring,abs_mul,absP v]
    exact ml v (g.size _ _)
  have m : abs (F X i-F (shoot F l X a) i) ≤ e :=
    reverse (tr (g.lipschitz (mn v g.bp) close i)
      (tr (eqle (show K*((a-l)*B) = (a-l)*(B*K) by cring))
        (tr (mr (lower q.left.2 (refl l)) (mn g.bp g.kp)) size)))
  have d := span m (h a ⟨refl _,q.ord⟩)
  unfold shoot
  rw [show X i+(b-l)*F X i-(X i+(a-l)*F X i)-(b-a)*z=(b-a)*(F X i-z) by cring,
      abs_mul, absP (sub_nonneg q.ord), add_comm D e]
  exact ml (sub_nonneg q.ord) d

-- A finite Euler polygon, constructed by adjoining straight segments.
theorem polygon (g : Regular F B K) (ord : l ≤ r) (pe : 0 < e) (X : Vec I) :
    ∃ x, x l = X ∧ Approx F l r x e := by
  classical
  refine subdivide (P := fun a b => ∀ u : Vec I, ∃ x, x a = u ∧ Approx F a b x e)
    ord ?_ ?_ X
  · obtain ⟨δ,p,h⟩ := margin (B*K) pe
    exact ⟨δ,p,fun a b _ z u => ⟨shoot F a u,funext fun i => by unfold shoot; cring,
      straight g u (tr (mr z (mn g.bp g.kp)) h)⟩⟩
  intro a b c q _ h j u
  obtain ⟨x,hx,gx⟩ := h u
  obtain ⟨y,hy,gy⟩ := j (x b)
  let v := fun t => if t ≤ b then x t else y t
  have ll (t) (w : In a b t) : x t = v t := (if_pos w.2).symm
  have rr (t) (w : In b c t) : y t = v t := by
    unfold v
    split
    · rename_i z
      rw [le_antisymm _ _ z w.1,hy]
    rfl
  exact ⟨v,(ll a ⟨refl _,q.ord⟩).symm.trans hx,(gx.change ll).join (gy.change rr)⟩

-- Subdivide to remove an arbitrarily small local oscillation.
theorem integrateBound {f : R → R} {D : R} (ord : l ≤ r)
    (h : ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ a b, Seg l r a b → b-a ≤ δ →
      abs (f b-f a) ≤ (b-a)*(D+ε)) : abs (f r-f l) ≤ (r-l)*D := by
  apply shrink
  intro e pe
  obtain ⟨ε,p,w⟩ := margin (r-l) pe
  have q : abs (f r-f l) ≤ (r-l)*(D+ε) := by
    refine subdivide (P := fun a b => abs (f b-f a) ≤ (b-a)*(D+ε)) ord (h ε p) ?_
    intro a b c _ _ L H
    exact tr (span H L) (eqle (by cring))
  exact tr q (lin w (by cring))

theorem compare (g : Regular F B K) (h : Approx F l r x e) (j : Approx F l r y u)
    (pe : 0 ≤ e) (pu : 0 ≤ u) (o : l ≤ r) (pd : 0 ≤ d)
    (w : ∀ t, In l r t → Near d (x t) (y t)) (i : I) :
    abs ((x r i-y r i)-(x l i-y l i)) ≤ (r-l)*(K*d+e+u) := by
  apply integrateBound (f := fun t => x t i-y t i) o
  intro ε p
  let M := (B+e)*K
  let N := (B+u)*K
  obtain ⟨δ,z,v⟩ := margin (M+N) p
  refine ⟨δ,z,?_⟩
  intro a b q size
  have step {x : Path I} {e : R} (h : Approx F l r x e) (pe : 0 ≤ e) :
      abs (x b i-x a i-(b-a)*F (x a) i) ≤ (b-a)*((b-a)*((B+e)*K)+e) := by
    apply h i a b q
    intro t ht
    have s := h.slow g a t ⟨q.lo,ht.1,tr ht.2 q.hi⟩
    exact tr (g.lipschitz (mn (sub_nonneg ht.1) (add_nonneg g.bp pe)) s i)
      (tr (eqle (show K*((t-a)*(B+e)) = (t-a)*((B+e)*K) by cring))
        (mr (lower ht.2 (refl _)) (mn (add_nonneg g.bp pe) g.kp)))
  have m := step h pe
  have n := step j pu
  have rate := g.lipschitz pd (w a q.left) i
  have L : abs ((b-a)*(F (x a) i-F (y a) i)) ≤ (b-a)*(K*d) := by
    rw [abs_mul,absP (sub_nonneg q.ord)]
    exact ml (sub_nonneg q.ord) rate
  have small := tr (mr size (add_nonneg (mn (add_nonneg g.bp pe) g.kp)
    (mn (add_nonneg g.bp pu) g.kp))) v
  rw [← abs_neg] at n
  refine tr (tri (tri m n rfl) L (by cring)) ?_
  unfold M N at *
  exact lin (ml (sub_nonneg q.ord) small) (by cring)

#print axioms polygon
#print axioms compare
end Flow
