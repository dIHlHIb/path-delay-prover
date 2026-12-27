import Trajectory
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

open Inspect (Frame)
variable {p : Net} {ok : p.valid=true} {q : Params p} {N k i : Nat} {u : Track} {A r : R}

def Fits (q : Params p) (raw : Slab) (r : R) (a : State) :=
  ∀ j, ∀ h : j<raw.size, band r raw[j] (obs q j a)

theorem stageObs (q : Params p) (a : State) {i : Nat} {c : Layout.Kind}
    (l : Stage p i) (h : Layout.enabled p i c) :
    obs q (Layout.index p i c) a=value q a i c := by
  simp only [obs,(Layout.loc l.1 l.2 h).2]
theorem bezBound (t : UnitI r) (f : Curve) : In (Z f.low) (Z f.high) (bez r f) := by
  have m {a b c d : R} (l : In a b c) (h : In a b d) : In a b (mix r c d) :=
    ⟨tr (eqle (mixConst r _).symm) (mixMono t l.1 h.1),tr (mixMono t l.2 h.2) (eqle (mixConst _ _))⟩
  apply m <;> apply m <;> constructor <;> apply zle <;> simp only [Curve.low,Curve.high] <;> omega

theorem boundRamp (ok : p.valid=true) (k : Nat) (t : UnitI r) :
    abs (bez r (ramp p.m k).lo) ≤ V+V := by
  have e : 0 ≤ (ramp p.m k).lo.low ∧ (ramp p.m k).lo.high ≤ S := by
    have m := mPos ok
    have d : 0 ≤ S/(20*p.m) := Int.ediv_nonneg (by decide) (by omega)
    have v (j : Int) (h : 0 ≤ j) := Int.mul_nonneg (show 0 ≤ 2*k+j by omega) d
    have := v 0 (by decide); have := v 1 (by decide); have := v 2 (by decide)
    simp only [ramp,fixed,Curve.low,Curve.high]
    have : 0 ≤ S := by decide
    omega
  have w := bezBound t (ramp p.m k).lo
  rw [absP (tr (znn e.1) w.1)]
  exact tr (tr w.2 (zle e.2)) (plusR _ (nn Vp))

variable {f : Frame} {raw : Slab} {es : List Edge}
namespace Checked
variable (c : Checked f raw es)
include c
theorem known {q : Params f.p} {a : State} (x : Fits q raw r a)
    (b : Stage f.p i) {m : Layout.Kind} (e : Layout.enabled f.p i m) :
    (col (f.stage i) m).ordered=true ∧ band r (col (f.stage i) m) (value q a i m) ∧
      (UnitI r → abs (value q a i m) ≤ V+V) := by
  have hi : Layout.index f.p i m < raw.size := by rw [c.len]; exact (Layout.loc b.1 b.2 e).1
  have w := x _ hi
  rw [c.read b e,getElem!_pos raw _ hi,← stageObs q a b e]
  refine ⟨Array.all_eq_true.mp c.order _ hi,w,?_⟩
  intro t
  have v := Array.all_eq_true.mp c.bounds _ hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  have l := tr (zle (Int.le_of_lt v.1)) (tr (bezBound t _).1 w.1)
  have g := tr w.2 (tr (bezBound t _).2 (zle (Int.le_of_lt v.2)))
  rw [show -2*S= -(S+S) by omega,ZN,ZA] at l
  rw [show 2*S=S+S by omega,ZA] at g
  exact bound g (lin l (by unfold V; cring))

variable {q : Params f.p} {ok : f.p.valid=true}
    (run : Trial ok q N u A) (hk : f.k<N) (t : UnitI r) (a : Fits q raw r (u f.k r))
include run hk t a

theorem enclosed : Enclosed f q (u f.k r) r := by
  have left : f.stage 0=({x:=ramp f.p.m f.k} : Bands) := by rw [Frame.stage,c.b,Layout.input]
  have right : f.stage (f.p.n+1)=({} : Bands) := by rw [Frame.stage,c.b,Layout.stop]
  refine ⟨c.pv,t,?_,?_,?_,?_,fun _ l e => (c.known a l (m := .Y) e).2.1,
    fun _ l e g => (c.known a l (m := .W) ⟨e,g⟩).2.1⟩
  · intro i m
    by_cases j : i=0
    · rw [j,left]; exact flat _
    by_cases k : i=f.p.n+1
    · rw [k,right]; exact flat _
    exact (c.known a (i := i) ⟨by omega,by omega⟩ (m := .X) trivial).1
  · intro i l e
    exact (c.known a l (m := .N) e).1
  · intro i m
    by_cases j : i=0
    · rw [j,left]; exact fixedBand (run.input hk t)
    by_cases k : i=f.p.n+1
    · rw [k,right]
      apply fixedBand (c := Delay.flat 0)
      rw [x,run.still hk t _ (by omega),flatB,Z0]
    exact (c.known a (i := i) ⟨by omega,by omega⟩ (m := .X) trivial).2.1
  intro i l
  by_cases e : f.p.stack i=0
  · rw [Frame.stage,c.b,Layout.read _ _ _ l.1 l.2]
    simp only [Layout.stage,e,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    apply fixedBand (c := Delay.flat 0)
    rw [z,run.still hk t _ (by rw [show (2*i+1)/2=i by omega]; omega),flatB,Z0]
  exact (c.known a l (m := .N) e).2.1

theorem boundedState (j : Nat) : abs (u f.k r j) ≤ V+V := by
  by_cases dead : j/2>f.p.n ∨ j=1 ∨ (j%2=1 ∧ f.p.stack (j/2)=0)
  · rw [run.still hk t j dead,abs_zero]
    exact add_nonneg (nn Vp) (nn Vp)
  by_cases h0 : j=0
  · subst j
    change abs (x (u f.k r) 0) ≤ _
    rw [run.input hk t]
    exact boundRamp ok _ t
  have m : Stage f.p (j/2) := ⟨by omega,by omega⟩
  by_cases e : j%2=1
  · have g := (c.known a m (m := .N) (by change f.p.stack (j/2)≠0; omega)).2.2 t
    simpa only [value,z,show 2*(j/2)+1=j by omega] using g
  have g := (c.known a m (m := .X) trivial).2.2 t
  simpa only [value,x,show 2*(j/2)=j by omega] using g

theorem unclipped : auxiliary ok q f.k A (u f.k r)=field ok q f.k (u f.k r) := by
  have e : limited A (u f.k r)=u f.k r :=
    funext fun j => clipId (tr (c.boundedState run hk t a j) run.wide)
  rw [auxiliary,e]

#print axioms enclosed
#print axioms unclipped
end Checked
end Delay.Path.Circuit
