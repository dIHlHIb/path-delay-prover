import Trapping
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

-- A finite tagged partition with mesh at most d, together with its sum.
inductive Sum (f : R → R) (d : R) : R → R → R → Prop
  | cell {a b t} (tag : In a b t) (small : b-a≤d) : Sum f d a b ((b-a)*f t)
  | join {a b c v w} (left : Sum f d a b v) (right : Sum f d b c w) : Sum f d a c (v+w)

variable {f : R → R} {d a b v : R}
theorem Sum.order (h : Sum f d a b v) : a≤b := by
  induction h with
  | cell w _ => exact tr w.1 w.2
  | join _ _ l r => exact tr l r

theorem partitions (f : R → R) (p : 0<d) (o : a≤b) : ∃ v, Sum f d a b v :=
  subdivide (P := fun a b => ∃ v, Sum f d a b v) o
    ⟨d,p,fun _ _ s k => ⟨_,.cell ⟨refl _,s.ord⟩ k⟩⟩
    (fun _ _ _ _ _ l r => ⟨_,.join l.choose_spec r.choose_spec⟩)

def Integral (f : R → R) (a b v : R) :=
  a≤b ∧ ∀ ε, 0<ε → ∃ d, 0<d ∧ ∀ w, Sum f d a b w → abs (v-w)<ε

theorem sumError {x : R → R} {M : R} (h : Primitive 0 1 f x 0)
    (lip : ∀ a b, Seg 0 1 a b → abs (f b-f a)≤(b-a)*M)
    (p : 0≤M) (g : Sum f d a b v) (s : Seg 0 1 a b) :
    abs (x b-x a-v)≤(b-a)*(d*M) := by
  induction g with
  | @cell a b t tag small =>
    rw [← add_zero (d*M)]
    apply h a b s
    intro r w
    rcases le_total r t with l|l
    · exact reverse (tr (lip _ _ (s.trans ⟨w.1,l,tag.2⟩))
        (mr (tr (Flow.lower tag.2 w.1) small) p))
    exact tr (lip _ _ (s.trans ⟨tag.1,l,w.2⟩)) (mr (tr (Flow.lower w.2 tag.1) small) p)
  | @join a b c v w l r ih jh =>
    rw [show c-a=(b-a)+(c-b) by cring,add_mul]
    exact tri (ih ⟨s.lo,l.order,tr r.order s.hi⟩)
      (jh ⟨tr s.lo l.order,r.order,s.hi⟩) (by cring)

variable {p : Net} {q : Params p} {ok : p.valid=true} {u : Track} {N k : Nat}
theorem Solution.regular (h : Solution ok q N u) (m : k<N) :
    ∃ M, 0≤M ∧ ∀ a b, Seg 0 1 a b →
      Near ((b-a)*M) (field ok q k (u k b)) (field ok q k (u k a)) := by
  obtain ⟨P,w⟩ := h.finite
  let A := V+V+abs P
  have posA := add_nonneg (add_nonneg (nn Vp) (nn Vp)) (abs_nonneg P)
  have e (t : R) (s : UnitI t) : field ok q k (u k t)=auxiliary ok q k A (u k t) := by
    have l : limited A (u k t)=u k t := funext fun j => clipId (tr (w _ m t s j)
      (tr (mag P) (plusL _ (add_nonneg (nn Vp) (nn Vp)))))
    rw [auxiliary,l]
  obtain ⟨B,K,g⟩ := bounded ok q k posA
  have v := (changeField e (h.equation k m)).slow g
  refine ⟨B*K,mn g.bp g.kp,?_⟩
  intro a b s
  rw [e b s.right,e a s.left,show (b-a)*(B*K)=K*((b-a)*(B+0)) by cring]
  exact g.lipschitz (mn (sub_nonneg s.ord) (add_nonneg g.bp (refl _))) (v _ _ s)

theorem Solution.integral (h : Solution ok q N u) (m : k<N) (s : Seg 0 1 a b) (i : Nat) :
    Integral (fun t => field ok q k (u k t) i) a b (u k b i-u k a i) := by
  obtain ⟨M,pM,w⟩ := h.regular m
  refine ⟨s.ord,?_⟩
  intro ε e
  obtain ⟨d,pd,_,le⟩ := exists_small ((b-a)*M) e
  refine ⟨d,pd,?_⟩
  intro v j
  apply lt_of_le_of_lt (sumError (h.equation _ m i) (fun a b t => w a b t i) pM j s)
  rw [show (b-a)*(d*M)=d*((b-a)*M) by cring]
  exact le

#print axioms partitions
#print axioms Solution.integral
end Delay.Path.Circuit
