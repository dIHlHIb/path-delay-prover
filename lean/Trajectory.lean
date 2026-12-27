import Observations
import GridCompact
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

abbrev Track := Nat → Flow.Path Nat
def initial (p : Net) : State := fun j =>
  if j%2=1 ∧ 1 ≤ j/2 ∧ j/2 ≤ p.n then Z (Layout.initZ p (j/2)) else 0

structure JoinedRun (p : Net) (N : Nat) (u : Track) : Prop where
  start : u 0 0=initial p
  join : ∀ k, u k 1=u (k+1) 0
  tail : ∀ k, N ≤ k → ∀ t, UnitI t → u k t=u k 0

-- No clipping and no certificate in this equation. The bound is
-- existential and may depend on the whole candidate curve.
structure Solution {p : Net} (ok : p.valid=true) (q : Params p) (N : Nat) (u : Track)
    : Prop extends JoinedRun p N u where
  finite : ∃ M, ∀ k, k<N → ∀ t, UnitI t → ∀ j, abs (u k t j) ≤ M
  equation : ∀ k, k<N → Approx (field ok q k) 0 1 (u k) 0

structure Trial {p : Net} (ok : p.valid=true) (q : Params p) (N : Nat) (u : Track)
    (A : R) : Prop extends JoinedRun p N u where
  wide : V+V ≤ A
  eqn : ∀ k, k<N → Approx (auxiliary ok q k A) 0 1 (u k) 0

variable {p : Net} {ok : p.valid=true} {q : Params p} {N k i : Nat} {u : Track} {A r : R}

theorem extend (ok : p.valid=true) (q : Params p) (N : Nat) :
    ∃ u, Trial ok q N u (V+V) := by
  let seg (k) (v : State) := (continuation ok q k (add_nonneg (nn Vp) (nn Vp)) v).choose
  let step (k : Nat) (v : State) := if k<N then seg k v else fun _ : R => v
  let b : Nat → State := Nat.rec (initial p) (fun k v => step k v 1)
  have e (k) : step k (b k) 0=b k := by
    unfold step; split
    · exact (continuation ok q k (add_nonneg (nn Vp) (nn Vp)) (b k)).choose_spec.1
    rfl
  refine ⟨fun k => step k (b k),⟨e 0,fun k => (e (k+1)).symm,?_⟩,refl _,?_⟩
  · intro k h t _
    simp only [step,if_neg (Nat.not_lt_of_ge h)]
  intro k h
  rw [show step k (b k)=seg k (b k) by simp [step,h]]
  exact (continuation ok q k (add_nonneg (nn Vp) (nn Vp)) (b k)).choose_spec.2

theorem changeField {F G : Flow.Field Nat} {x : Flow.Path Nat}
    (e : ∀ t, UnitI t → F (x t)=G (x t)) (h : Approx F 0 1 x 0) :
    Approx G 0 1 x 0 := by
  intro i a b s v D f
  apply h i a b s v D
  intro t z; dsimp only; rw [e t (s.atPoint z)]; exact f t z

theorem trialOfSolution (h : Solution ok q N u) : ∃ A, Trial ok q N u A := by
  obtain ⟨M,L⟩ := h.finite
  refine ⟨V+V+abs M,h.toJoinedRun,plusR _ (abs_nonneg _),?_⟩
  intro k hk
  apply changeField _ (h.equation k hk)
  intro t z
  have e : limited (V+V+abs M) (u k t)=u k t :=
    funext fun j => clipId (tr (L k hk t z j) (tr (mag M) (plusL _ (add_nonneg (nn Vp) (nn Vp)))))
  rw [auxiliary,e]

theorem constantRate {f x : R → R} {c : R} (h : Primitive 0 1 f x 0)
    (e : ∀ t, f t=c) (t : UnitI r) : x r=x 0+r*c := by
  have d := h 0 r ⟨refl _,t.1,t.2⟩ c 0 (fun v _ => by rw [e,az]; exact refl _)
  rw [add_zero,mul_zero] at d
  exact lc (absZ d) 1 (by cring)

theorem positiveN (ok : p.valid=true) : 1 ≤ p.n := by
  simp only [Net.valid,Bool.and_eq_true,decide_eq_true_eq] at ok; omega
theorem startX (p : Net) (i : Nat) : x (initial p) i=0 := by
  simp only [initial,x,if_neg (by omega : ¬(2*i%2=1 ∧ 1 ≤ 2*i/2 ∧ 2*i/2 ≤ p.n))]
theorem startZ (a : Stage p i) : z (initial p) i=Z (Layout.initZ p i) := by
  obtain ⟨l,m⟩ := a
  simp only [initial,z,if_pos (by omega : (2*i+1)%2=1 ∧ 1 ≤ (2*i+1)/2 ∧ (2*i+1)/2 ≤ p.n),
    show (2*i+1)/2=i by omega]
  rw [if_pos (by omega)]

theorem empty (p : Net) (j : Nat) (a : (j/2>p.n) ∨ j=1 ∨
    (j%2=1 ∧ p.stack (j/2)=0)) : initial p j=0 := by
  unfold initial
  split
  · rename_i h
    have e : p.stack (j/2)=0 := by omega
    simp [Layout.initZ,e,Z0]
  rfl

theorem bezZero (f : Curve) : bez 0 f=Z f.a := by unfold bez mix; cring
theorem bezOne (f : Curve) : bez 1 f=Z f.c := by unfold bez mix; cring
theorem rampShape (ok : p.valid=true) (k : Nat) :
    let f := (ramp p.m k).lo
    f.c=(ramp p.m (k+1)).lo.a ∧
    f.b-f.a=f.c-f.b ∧ 2*(f.b-f.a)*p.m=inputSlope p k := by
  have m := mPos ok
  let d := S/(20*p.m)
  have v : 0 ≤ d := Int.ediv_nonneg (by decide) (by omega)
  have e : 20*p.m*d=S := by
    have g := Int.emod_add_ediv S (20*p.m)
    simp only [Net.valid,Bool.and_eq_true,beq_iff_eq] at ok
    unfold d; omega
  simp only [ramp,fixed,Int.ofNat_succ,Int.mul_add,Int.mul_one,Int.add_zero]
  refine ⟨trivial,?_⟩
  unfold inputSlope rising
  simp only [decide_eq_true_eq]
  change min S ((2*k+1)*d)-min S (2*k*d)=min S ((2*k+2)*d)-min S ((2*k+1)*d) ∧
    2*(min S ((2*k+1)*d)-min S (2*k*d))*p.m=_
  split
  · rename_i b
    have l := Int.mul_le_mul_of_nonneg_right (show 2*(k:Int)+2 ≤ 20*p.m by omega) v
    have r : 2*d*p.m=S/10 := by
      rw [Int.mul_right_comm]
      rw [Int.mul_assoc] at e ⊢
      unfold S at *; omega
    simp only [Int.add_mul,Int.one_mul] at l ⊢
    rw [show min S (2*k*d+d)-min S (2*k*d)=d by omega]
    exact ⟨by omega,r⟩
  rename_i b
  have l := Int.mul_le_mul_of_nonneg_right (show 20*p.m ≤ 2*(k:Int) by omega) v
  simp only [Int.add_mul,Int.one_mul]
  rw [Int.min_eq_left (by omega : S ≤ 2*k*d+d),Int.min_eq_left (by omega : S ≤ 2*k*d),
    Int.min_eq_left (by omega : S ≤ 2*k*d+2*d),Int.sub_self,Int.mul_zero,Int.zero_mul]
  exact ⟨rfl,rfl⟩

namespace Trial
variable (h : Trial ok q N u A)
include h
theorem posA : 0 ≤ A := tr (add_nonneg (nn Vp) (nn Vp)) h.wide
theorem still (hk : k<N) (t : UnitI r) (j : Nat) (a : (j/2>p.n) ∨ j=1 ∨
    (j%2=1 ∧ p.stack (j/2)=0)) : u k r j=0 := by
  induction k generalizing r with
  | _ =>
    have e := constantRate (c := 0) (h.eqn _ hk j) (by
      intro v
      simp only [auxiliary,field,Params.node]
      split
      · split
        · omega
        split
        · rw [zero_mul]
        have eq : p.stack (j/2)=0 := by omega
        rw [eq,if_pos (by decide : ((0:Int)==0)=true),zero_mul]
      rfl) t
    rw [e,mul_zero,add_zero]
    first | (rw [h.start]; exact empty p j a) |
      (rename_i ih; rw [← h.join]; exact ih (by omega) ⟨zero_le_one,refl _⟩)

theorem input (hk : k<N) (t : UnitI r) :
    x (u k r) 0=bez r (ramp p.m k).lo := by
  have prev (l) (hl : l<N) (r : R) (t : UnitI r) :
      x (u l r) 0=x (u l 0) 0+r*(Z (inputSlope p l)*inv (Z p.m)) :=
    constantRate (h.eqn l hl 0) (by intro v; simp only [auxiliary,field,
      if_pos (Nat.zero_le p.n),if_pos rfl]; rfl) t
  have step (j : Nat) (r : R) (hk : j<N) (t : UnitI r)
      (beginAt : x (u j 0) 0=Z (ramp p.m j).lo.a) :
      x (u j r) 0=bez r (ramp p.m j).lo := by
    rw [prev _ hk r t,beginAt]
    obtain ⟨_,b,c⟩ := rampShape ok j
    have m := invE (zp (mPos ok))
    have e := congrArg Z b
    rw [ZS,ZS] at e
    rw [← c,ZM,ZM,ZS,show Z 2=1+1 by rw [show (2:Int)=1+1 by decide,ZA,Z1]]
    unfold bez mix
    refine lc m (r*((1+1)*(Z (ramp p.m j).lo.b-Z (ramp p.m j).lo.a))) ?_
    exact lc e (r*r) (by cring)
  induction k generalizing r with
  | zero =>
    apply step _ _ hk t
    rw [h.start,startX]
    simp [ramp,fixed,Int.min_eq_right (by decide : (0:Int) ≤ S),Z0]
  | succ k ih =>
    apply step _ _ hk t
    rw [← h.join,ih (by omega) ⟨zero_le_one,refl _⟩,bezOne,(rampShape ok _).1]
end Trial

#print axioms extend
#print axioms trialOfSolution
#print axioms Trial.input
#print axioms Trial.still
end Delay.Path.Circuit
