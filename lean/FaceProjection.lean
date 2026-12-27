import RealProject
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

open Inspect (Frame)
structure Enclosed (f : Frame) (q : Params f.p) (u : State) (r : R) : Prop where
  pv : pivots f.p=some f.d
  t : UnitI r
  xo : ∀ i, i ≤ f.p.n+1 → (f.stage i).x.ordered=true
  zo : ∀ i, Stage f.p i → f.p.stack i ≠ 0 → (f.stage i).z.ordered=true
  X : ∀ i, i ≤ f.p.n+1 → band r (f.stage i).x (x u i)
  N : ∀ i, Stage f.p i → band r (f.stage i).z (z u i)
  A : ∀ i, Stage f.p i → f.p.pair=true → band r (f.stage i).y (Y q u i)
  B : ∀ i, Stage f.p i → f.p.pair=true → f.p.stack i=1 → band r (f.stage i).w (W q u i)

theorem opp {s : Int} (h : Sign s) : Sign (-s) := by unfold Sign at *; omega

variable {f : Frame} {q : Params f.p} {u : State} {r : R} {i : Nat} {s : Int}
namespace Enclosed
variable (h : Enclosed f q u r)
include h
theorem ok : f.p.valid=true := (Pass.equations h.pv).1
omit h in
theorem boxEq (m : i ≤ f.p.n) : f.box i=tighten f.p f.b i := by
  rw [Frame.box,Inspect.boxes,getElem!_pos _ i (by simp; omega)]
  simp
theorem boxO (m : i ≤ f.p.n) : (f.box i).ordered=true := by
  rw [boxEq (f := f) m]; exact tightenedOrder _ _ _ (h.xo i (by omega))
theorem boxIn (m : i ≤ f.p.n) : band r (f.box i) (x u i) := by
  rw [boxEq (f := f) m]
  by_cases e : i=0
  · subst i; simp only [tighten,beq_self_eq_true,Bool.or_true,↓reduceIte]
    exact h.X _ (by omega)
  exact tightenR h.ok h.t ⟨by omega,m⟩ (h.X _ (by omega)) (h.X _ (by omega))
    (h.X _ (by omega)) (h.A _ ⟨by omega,m⟩)
variable (a : Stage f.p i) (sg : Sign s)
include a sg

theorem yBand (face : Y q u i=bez r (f.y i s)) :
    band r (f.yx i s) (x u i) := by
  obtain ⟨l,m⟩ := a
  have T := sumB (i := i) h.t h.ok sg (h.boxIn (by omega)) (h.X _ (by omega))
  have w := divB (m := Z s*(Y q u i-x u i)) h.t (q.load h.ok ⟨l,m⟩) _ (tr (eqle
    (lc (rowY q u h.ok ⟨l,m⟩) (Z s) (by cring))) T)
  apply narrowR h.t (opp sg) (h.boxIn m)
  change _ ≤ bez r (((f.adj i s).map (solve (f.p.cap i))).zip ((f.y i s).map (s*·)) (·-·))
  rw [subB,scaleB,ZN,← face]
  exact lin w (by rw [Frame.adj,adj]; cring)

theorem wBand (face : W q u i=bez r (f.w i s)) :
    band r (f.wx i s) (x u i) := by
  have m := a.2
  have T := sumB (i := i) h.t h.ok sg (h.boxIn (by omega)) (h.X _ (by omega))
  let zf := ((f.stage i).z.side s).zip (flat S) (·-·)
  let zz := (zf.map (s*·)).map (fun v => up v 4)
  have b : Z s*quarter (z u i-V) ≤ V*bez r zz := by
    apply cut four
    have g := bezMap (A := 1) (B := Z 4) (f := fun x => up x 4) h.t
      (fun n => by rw [one_mul]; exact intUp _ (by decide)) (zf.map (s*·))
    rw [one_mul,scaleB] at g
    unfold zf at g; rw [subB,flatB] at g
    have n := sideR (h.N i a) sg
    have v := ml (nn Vp) (tr (lin n (c := Z s*(z u i-V)) (d := Z s*(bez r ((f.stage i).z.side s)-Z S))
      (by unfold V; cring)) g)
    rw [mul_left_comm,quarterEq]
    exact lin v (by unfold zz zf; cring)
  have G := add_le_add T b
  let F := (f.adj i s).zip zz (·+·)
  have w := divB (m := Z s*(W q u i-x u i)) h.t (q.load h.ok a) F (lin G (by
    unfold F; rw [addB,Frame.adj,adj]
    refine lc (rowY q u h.ok a) (-Z s) ?_
    exact lc (rowW q u h.ok a) (-Z s) (by cring)))
  apply narrowR h.t (opp sg) (h.boxIn m)
  change _ ≤ bez r ((F.map (solve (f.p.cap i))).zip ((f.w i s).map (s*·)) (·-·))
  rw [subB,scaleB,ZN,← face]
  exact lin w (by cring)

omit sg in
theorem betweenCharges {g w : Curve} (z0 : Z s*(W q u i-Y q u i) ≤ Z s*(bez r w-bez r g)) :
    Z s*z u i ≤ bez r (w.zip g (fun v y => s*S+4*times (f.p.cap i) (s*(v-y)))) := by
  let T := ((w.zip g (·-·)).map (s*·)).map (times (f.p.cap i))
  have t := bezMap h.t (timesR (q.loads i a)) ((w.zip g (·-·)).map (s*·))
  rw [scaleB,subB] at t
  have z1 := ml (nn four) (tr (ml (nn (q.load h.ok a).good) z0) t)
  apply cut Vp
  change _ ≤ V*bez r ((flat (s*S)).zip (T.map (4*·)) (·+·))
  rw [addB,flatB,ZM,scaleB]
  have e := congrArg (Z 4*·) (rowW q u h.ok a)
  dsimp only at e
  rw [quarterEq] at e
  exact lin z1 (by unfold T V at *; exact lc e (Z s) (by cring))

theorem yNode (pair : f.p.pair=true) (face : Y q u i=bez r (f.y i s)) :
    band r (f.yz i s) (z u i) := by
  unfold Frame.yz
  split
  · rename_i e
    apply narrowR h.t sg (h.N i a)
    apply h.betweenCharges a (s := s) (w := f.w i s) (g := f.y i s)
    rw [← face]
    exact lin (sideR (h.B i a pair (beq_iff_eq.mp e)) sg) (by rw [Frame.w]; cring)
  exact h.N i a

theorem wNode (pair : f.p.pair=true) (face : W q u i=bez r (f.w i s)) :
    band r (f.wz i s) (z u i) := by
  apply narrowR h.t (opp sg) (h.N i a)
  have g := h.betweenCharges a (s := -s) (w := f.w i s) (g := f.y i s) (by
    rw [ZN,← face]
    exact lin (sideR (h.A i a pair) sg) (by unfold Frame.y; cring))
  simp only [show ∀ x y : Int, -s*(x-y)=s*(y-x) from fun x y => by
    rw [Int.neg_mul,← Int.mul_neg,Int.neg_sub]] at g
  simpa only [Curve.zip] using g

theorem prevBand (pair : f.p.pair=true) (pc : 0 < f.p.link i) (face : x u i=bez r (f.face i s)) :
    band r (f.shrink i s) (x u (i-1)) := by
  have m := a.2
  have v := h.boxIn (i := i-1) (by omega)
  simp only [Frame.shrink]
  split
  · apply narrowR h.t sg v
    unfold Frame.dist
    simp only [Int.max_comm (s*_)]
    apply tr _ (weak h.t _ _ _)
    let D := ((f.y i s).zip (f.face i s) (·-·)).map (s*·)
    let N := ((f.stage (i+1)).x.side (-s)).map (dot (-s*f.p.link (i+1)))
    let F := (D.map (times (f.p.cap i))).zip N (·+·)
    have b := bezMap h.t (timesR (q.loads i a)) D
    have l : Z s*(Y q u i-x u i) ≤ bez r D := by
      unfold D; rw [scaleB,subB,← face]
      exact lin (sideR (h.A i a pair) sg) (by unfold Frame.y; cring)
    have n := splitBound h.t (linkN h.ok (i+1)) (h.X (i+1) (by omega)) (opp sg)
    rw [ZN] at n
    have d : Z (f.p.link i)*(Z s*x u (i-1)) ≤ V*bez r F := by
      unfold F; rw [addB]
      exact lin2 (tr (ml (nn (q.load h.ok a).good) l) b) n (by
        unfold N
        have e := rowY q u h.ok a
        unfold neighbors at e
        exact lc e (Z s) (by cring))
    apply cut (zp pc)
    have r1 := bezMap (A := 1) (B := Z (f.p.link i)) (f := fun x => up x (f.p.link i))
      h.t (fun n => by rw [one_mul]; exact intUp n pc) (F.map (·*S))
    rw [one_mul,show F.map (·*S)=F.map (S*·) by simp only [Curve.map,Int.mul_comm _ S],scaleB] at r1
    rw [show F.map (S*·)=F.map (·*S) by simp only [Curve.map,Int.mul_comm _ S]] at r1
    exact tr d r1
  exact v

#print axioms yBand
#print axioms wBand
#print axioms prevBand
#print axioms wNode
end Enclosed
end Delay.Path.Circuit
