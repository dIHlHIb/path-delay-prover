import FaceProjection
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

open Inspect (Frame)
variable {p : Net} {i k : Nat} {r : R} {s : Int}
theorem rateRange (ok : p.valid=true) (q : Params p) (k : Nat) :
    0 ≤ q.rate k ∧ range (factor p k) (q.rate k) := by
  have m : 0 ≤ p.duration.1 := by
    simp only [Net.valid,inRange,Bool.and_eq_true,decide_eq_true_eq] at ok; omega
  have z := znn (by decide : 0 ≤ S/10000)
  unfold Params.rate factor
  split
  · simp only [range,In,mapE,ZM]
    exact ⟨mn (tr (znn m) q.rise.1) z,mr q.rise.1 z,mr q.rise.2 z⟩
  exact ⟨nn Vp,refl V,refl V⟩

theorem divide {m C : R} {d e : Edge} (t : UnitI r) (c : Pivot d C)
    (z : C*m ≤ V*line r e) : m ≤ line r (mapE (solve d) e) :=
  cut c.good (tr z (lineMap t (solveR c.pos c.value) e))
theorem adjRate {C m H n : R} {d a b : Edge} {c : Int}
    (t : UnitI r) (z : Pivot d C) (pc : 0 ≤ Z c)
    (eq : C*m=H-Z c*n) (src : Z s*H ≤ V*line r a)
    (prev : Z (-s)*n ≤ line r b) :
    Z s*m ≤ line r (mapE (solve d) (plus a b c)) := by
  apply divide t z
  apply tr _ (plusRhs t _ _ _)
  rw [ZN] at prev
  exact lin2 src (ml pc prev) (lc eq (-Z s) (by cring))

theorem diagRate {C m H n w : R} {d a b g : Edge} {c e : Int}
    (t : UnitI r) (z : Pivot d C) (pc : 0 ≤ Z c) (pe : 0 ≤ Z e)
    (eq : C*m=H-Z c*n-Z e*w) (src : Z s*H ≤ V*line r a)
    (prev : Z (-s)*n ≤ line r b) (next : Z (-s)*w ≤ line r g) :
    Z s*m ≤ line r (mapE (solve d) (plus (plus a b c) g e)) := by
  apply divide t z
  apply tr _ (plusRhs t _ _ _)
  rw [ZN] at prev next
  apply tr _ (add_le_add (plusRhs t a b c) (refl _))
  exact lin2 (add_le_add src (ml pc prev)) (ml pe next) (lc eq (-Z s) (by cring))

variable {f : Frame} {q : Params f.p} {u : State}

def Stored (f : Frame) (ok : f.p.valid=true) :=
  Inspect.Saved (Inspect.refs ok f.k f.b) f.d f.pre f.post

namespace Enclosed
variable (h : Enclosed f q u r)
include h

theorem src {j : Nat} (a : Stage f.p i) (sg : Sign s) (allow : Allowed f.p i j)
    {g v w : Box} (go : g.ordered=true) (vo : v.ordered=true)
    (wo : f.p.stack i ≠ 0 → w.ordered=true)
    (G : band r g (x u (i-1))) (X : band r v (x u i)) (Y : band r w (z u i)) :
    Z s*q.source f.k u i j ≤ V*line r (f.timed i s g v w j) := by
  have b := realFlux (A := site q u i) h.t (q.thresholds i a) go vo wo G X Y sg allow
  obtain ⟨pz,wz⟩ := rateRange h.ok q f.k
  have d := lineMap h.t (timesR wz) (flux f.p i s g v w j)
  let C := Z (100*S)
  have P : 0 < C := zp (by decide)
  apply cut P
  have e := invE P
  rw [Params.source,Frame.timed]
  exact lin2 (ml pz b) (ml (nn P) d) (lc e (-Z s*(q.rate f.k *
    (site q u i).current (f.p.stack i) (strength i) j)) (by cring))

theorem base (a : Stage f.p i) (sg : Sign s) :
    Z s*q.source f.k u i ≤ V*line r (pick (Inspect.drive f.p f.k f.b i) s) := by
  have m := a.2
  rw [Inspect.drive,RowSystem.Sources.atSign _ sg]
  exact h.src a sg (.inl rfl) (h.boxO (by omega)) (h.boxO m) (h.zo i a)
    (h.boxIn (by omega)) (h.boxIn m) (h.N i a)

theorem pre (st : Stored f h.ok) (m : i ≤ f.p.n) (sg : Sign s) :
    Z s*preVal h.ok q f.k u i ≤ line r (pick f.pre[i]! s) := by
  rw [st.1 i m]
  induction i generalizing s with
  | zero =>
    have g : preVal h.ok q f.k u 0=Z (inputSlope f.p f.k) := by
      rw [preVal,L,if_pos rfl,mul_zero,add_zero]; rfl
    rw [g]
    change _ ≤ line r (pick ((-inputSlope f.p f.k,-inputSlope f.p f.k),
      (inputSlope f.p f.k,inputSlope f.p f.k)) s)
    rcases sg with a|a <;> subst s <;> simp [pick,line,mixConst,ZN,Z1,neg_mul,one_mul,refl]
  | succ i ih =>
    have a : Stage f.p (i+1) := ⟨by omega,m⟩
    rw [RowSystem.Sources.forward,RowSystem.Sources.atSign _ sg]
    exact adjRate h.t (leftPivot q h.pv a) (linkN h.ok _) (preEq h.ok q f.k u h.pv a)
      (h.base a sg) (ih (by omega) (opp sg))

theorem post (st : Stored f h.ok) (l : 1 ≤ i) (m : i ≤ f.p.n+1) (sg : Sign s) :
    Z s*postVal h.ok q f.k u i ≤ line r (pick f.post[i]! s) := by
  rw [st.2 i l m]
  generalize eq : f.p.n+1-i=j
  induction j generalizing i s with
  | zero =>
    rw [show i=f.p.n+1 by omega,postVal,lastLink,Z0]
    have t : velocity h.ok q f.k u (f.p.n+1)=0 := (matrix h.ok q).stop _ _
    rw [t,zero_mul,zero_mul,add_zero,mul_zero,RowSystem.Sources.reverseLine]
    rcases sg with e|e <;> subst s <;> simp [pick,line,mixConst,Z0,refl]
  | succ j ih =>
    have a : Stage f.p i := ⟨l,by omega⟩
    rw [RowSystem.Sources.reverseLine,RowSystem.Sources.atSign _ sg,show f.p.n-j=i by omega]
    exact adjRate h.t (piv h.ok q h.pv a).1 (linkN h.ok _)
      (postEq h.ok q f.k u h.pv a) (h.base a sg) (ih (i := i+1) (by omega) (by omega)
        (opp sg) (by omega))

variable (a : Stage f.p i) (sg : Sign s)
include a sg

theorem right (st : Stored f h.ok) (face : x u i=bez r (f.face i s)) :
    Z (-s)*postVal h.ok q f.k u (i+1) ≤ line r (f.useRight i s) := by
  have m := a.2
  simp only [Frame.useRight]
  split
  · rename_i g
    have b : Stage f.p (i+1) := by
      by_cases e : i=f.p.n
      · rw [e,lastLink] at g; contradiction
      exact ⟨by omega,by omega⟩
    have t : band r (fixed (f.face i s)) (x u (i+1-1)) :=
      by rw [Nat.add_sub_cancel,face]; exact ⟨refl _,refl _⟩
    have y := h.src b (opp sg) (.inl rfl) (g := fixed (f.face i s))
      (by simp [fixed,Box.ordered]) (h.xo _ (by omega)) (h.zo _ b) t
      (h.X _ (by omega)) (h.N _ b)
    have z := h.post st (i := i+2) (by omega) (by have := b.2; omega) sg
    apply adjRate h.t (piv h.ok q h.pv b).1 (linkN h.ok _) (postEq h.ok q f.k u h.pv b) y
    rw [Int.neg_neg]; exact z
  exact h.post st (by omega) (by omega) (opp sg)

theorem left (st : Stored f h.ok) (face : x u i=bez r (f.face i s)) :
    (f.useLeft i s).1.ordered=true ∧ band r (f.useLeft i s).1 (x u (i-1)) ∧
    Z (-s)*preVal h.ok q f.k u (i-1) ≤ line r (f.useLeft i s).2 := by
  obtain ⟨l,m⟩ := a
  have z := h.pre st (i := i-1) (by omega) (opp sg)
  have o := h.boxO (i := i-1) (by omega)
  simp only [Frame.useLeft]
  split
  · rename_i c
    simp only [Frame.force,Bool.and_eq_true,decide_eq_true_eq] at c
    have b : Stage f.p (i-1) := ⟨by omega,by omega⟩
    have y := h.prevBand ⟨l,m⟩ sg c.1.1 (Int.lt_of_lt_of_le (by decide) c.2) face
    have g : (f.shrink i s).ordered=true := by
      simp only [Frame.shrink]; split
      · exact narrowOrder sg o _ _
      exact o
    split
    · refine ⟨g,y,?_⟩
      have src := h.src b (opp sg) (.inl rfl)
        (h.xo (i-2) (by omega)) g (h.zo _ b)
        (h.X (i-2) (by omega)) y (h.N _ b)
      apply adjRate h.t (leftPivot q h.pv b) (linkN h.ok _) (preEq h.ok q f.k u h.pv b) src
      rw [Int.neg_neg]
      exact h.pre st (by omega) sg
    exact ⟨g,y,z⟩
  exact ⟨o,h.boxIn (by omega),z⟩

theorem voltageFace (st : Stored f h.ok) (face : x u i=bez r (f.face i s)) :
    Z s*velocity h.ok q f.k u i ≤ line r (f.xv i s) := by
  obtain ⟨o,g,l⟩ := h.left a sg st face
  exact diagRate h.t (piv h.ok q h.pv a).2 (linkN h.ok _) (linkN h.ok _)
    (diagEq h.ok q f.k u a)
    (h.src a sg (.inl rfl) o (v := fixed (f.face i s)) (by simp [Box.ordered,fixed])
      (h.zo _ a) g ⟨eqle face.symm,eqle face⟩ (h.N _ a)) l (h.right a sg st face)

#print axioms src
#print axioms voltageFace
end Enclosed
end Delay.Path.Circuit
