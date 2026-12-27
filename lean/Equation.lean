import Integral
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {f : R → R} {d a b v z D : R}
theorem Sum.center (h : Sum f d a b v) (g : ∀ t, In a b t → abs (f t-z) ≤ D) :
    abs (v-(b-a)*z) ≤ (b-a)*D := by
  induction h with
  | @cell a b t p _ =>
    rw [show (b-a)*f t-(b-a)*z=(b-a)*(f t-z) by cring,abs_mul,
      absP (sub_nonneg (tr p.1 p.2))]
    exact ml (sub_nonneg (tr p.1 p.2)) (g _ p)
  | @join a b c v w l r ih jh =>
    rw [show c-a=(b-a)+(c-b) by cring,add_mul _ _ D]
    exact tri (ih (fun _ t => g _ ⟨t.1,tr t.2 r.order⟩))
      (jh (fun _ t => g _ ⟨tr l.order t.1,t.2⟩)) (by cring)

theorem Integral.center (h : Integral f a b v) (g : ∀ t, In a b t → abs (f t-z) ≤ D) :
    abs (v-(b-a)*z) ≤ (b-a)*D := by
  apply shrink
  intro e p
  obtain ⟨d,q,u⟩ := h.2 e p
  obtain ⟨j,w⟩ := partitions f q h.1
  exact tri (w.center g) (nn (u j w)) (by cring)

-- Integrability itself bounds each coordinate of the field. Hold the
-- partition fixed and vary the tag on a single sufficiently short cell.
theorem Integral.size (h : Integral f 0 1 v) : ∃ B, 0≤B ∧ ∀ t, UnitI t → abs (f t)≤B := by
  obtain ⟨d,p,z⟩ := h.2 1 zero_lt_one
  let P (a b : R) := ∃ B, 0≤B ∧ ∀ t, In a b t → abs (f t)≤B
  apply subdivide (P := P) zero_le_one
  · refine ⟨d,p,?_⟩
    intro a b s m
    by_cases e : b≤a
    · refine ⟨abs (f a),abs_nonneg _,?_⟩
      intro t w
      rw [le_antisymm t a (tr w.2 e) w.1]; exact refl _
    have r := sub_pos (not_le.mp e)
    obtain ⟨l,u⟩ := partitions f p s.lo
    obtain ⟨j,w⟩ := partitions f p s.hi
    let C := abs (v-l-j)+1
    refine ⟨C*inv (b-a),mn (add_nonneg (abs_nonneg _) zero_le_one) (nz r),?_⟩
    intro t g
    have L := nn (z _ (.join (.join u (.cell g m)) w))
    apply cut r
    rw [mul_left_comm,invE r,mul_one,← absP (nn r),← abs_mul]
    exact tri (refl (abs (v-l-j))) (reverse L) (by cring)
  intro a b c _ _ l r
  obtain ⟨A,p,h⟩ := l
  obtain ⟨B,q,g⟩ := r
  refine ⟨A+B,add_nonneg p q,?_⟩
  intro t w
  rcases le_total t b with k|k
  · exact tr (h _ ⟨w.1,k⟩) (plusR _ q)
  exact tr (g _ ⟨k,w.2⟩) (plusL _ p)

structure Equation {p : Net} (ok : p.valid=true) (q : Params p) (N : Nat) (u : Track)
    : Prop extends JoinedRun p N u where
  integral : ∀ k, k<N → ∀ a b, Seg 0 1 a b → ∀ j,
    Integral (fun t => field ok q k (u k t) j) a b (u k b j-u k a j)

variable {p : Net} {ok : p.valid=true} {q : Params p} {N : Nat} {u : Track}

theorem Equation.solution (h : Equation ok q N u) : Solution ok q N u := by
  have eq (k) (m : k<N) : Approx (field ok q k) 0 1 (u k) 0 := by
    intro i a b s z D g
    rw [add_zero]
    exact (h.integral k m a b s i).center g
  have idle (j) (z : j/2>p.n) (k) (m : k<N) (t) (l : UnitI t) : u k t j=0 := by
    induction k generalizing t with
    | _ =>
      rw [constantRate (eq _ m j) (c := 0) (by intro; simp [field,Nat.not_le.mpr z]) l,
        mul_zero,add_zero]
      first | rw [h.start,empty _ _ (.inl z)] | rw [← h.join]; apply_assumption <;>
        first | omega | exact ⟨zero_le_one,refl _⟩
  refine ⟨h.toJoinedRun,?_,eq⟩
  let P (k j : Nat) (B : R) := ∀ t, UnitI t → abs (u k t j)≤B
  have each (k) (m : k<N) (j : Nat) : ∃ B, 0≤B ∧ P k j B := by
    obtain ⟨C,z,g⟩ := (h.integral k m _ _ (.self zero_le_one) j).size
    refine ⟨C+abs (u k 0 j),add_nonneg z (abs_nonneg _),?_⟩
    intro t l
    have w := (h.integral k m 0 t ⟨refl _,l.1,l.2⟩ j).center (D := C) (z := 0)
      (by intro r v; rw [sub0]; exact g r ⟨v.1,tr v.2 l.2⟩)
    rw [mul_zero,sub0,sub0] at w
    exact tri (tr w (tr (mr l.2 z) (eqle (one_mul _)))) (refl (abs (u k 0 j))) (by cring)
  have level (k) (m : k<N) : ∃ B, 0≤B ∧ ∀ j, P k j B := by
    obtain ⟨B,v,g⟩ := Flow.finite (P := P k) (2*p.n+2)
      (fun _ _ _ l z t a => tr (z t a) l) (fun j _ => each k m j)
    refine ⟨B,v,?_⟩
    intro j
    by_cases w : j<2*p.n+2
    · exact g j w
    intro t a; rw [idle j (by omega) k m t a,abs_zero]; exact v
  obtain ⟨B,_,w⟩ := Flow.finite (P := fun k B => ∀ j, P k j B) N
    (fun _ _ _ l z j t a => tr (z j t a) l) level
  exact ⟨B,fun k m t a j => w k m j t a⟩

theorem Solution.equationForm (h : Solution ok q N u) : Equation ok q N u :=
  ⟨h.toJoinedRun,fun _ m _ _ s => h.integral m s⟩
#print axioms Equation.solution
#print axioms Solution.equationForm
end Delay.Path.Circuit
