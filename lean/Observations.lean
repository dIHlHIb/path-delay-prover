import FaceRates
import Unpack
import RealDelay
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

open Inspect (Frame)
variable {p : Net} {k i : Nat} {s : Int} {r : R}

def value (q : Params p) (u : State) (i : Nat) : Layout.Kind → R
  | .X => x u i
  | .N => z u i
  | .Y => Y q u i
  | .W => W q u i
def obs (q : Params p) (j : Nat) (u : State) :=
  let a := Layout.pin p p.n j
  value q u a.i a.kind

def rate (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (i : Nat) : Layout.Kind → R
  | .X => velocity ok q k u i
  | .N => q.node k u i
  | .Y => q.source k u i * inv (q.C i)
  | .W => q.source k u i 3 * inv (q.C i)
def deriv (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (j : Nat) :=
  let a := Layout.pin p p.n j
  rate ok q k u a.i a.kind

theorem mPos (ok : p.valid=true) : 0 < p.m := by
  have := clockPos ok; unfold parts at this; omega

theorem flat (c : Curve) : (fixed c).ordered=true := by simp [fixed,Box.ordered]
theorem fixedBand {a : R} {c : Curve} (e : a=bez r c) : band r (fixed c) a :=
  ⟨eqle e.symm,eqle e⟩

variable {f : Frame} {q : Params f.p} {u : State}
namespace Enclosed
variable (h : Enclosed f q u r) (a : Stage f.p i) (sg : Sign s)
include h a sg

theorem yRate (pair : f.p.pair=true) (e : Y q u i=bez r (f.y i s)) :
    Z s*rate h.ok q f.k u i .Y ≤ line r (f.yv i s) := by
  have m := a.2
  have c := q.load h.ok a
  have zo (nz : f.p.stack i ≠ 0) : (f.yz i s).ordered=true := by
    unfold Frame.yz; split
    · exact narrowOrder sg (h.zo _ a nz) _ _
    exact h.zo _ a nz
  have v := h.src a sg (.inl rfl) (h.boxO (by omega))
    (narrowOrder (opp sg) (h.boxO m) _ _) zo (h.boxIn (by omega)) (h.yBand a sg e)
      (h.yNode a sg pair e)
  apply divide h.t c
  exact tr (eqle (by rw [rate]; exact lc (invE c.good) (Z s*q.source f.k u i) (by cring))) v

theorem wRate (pair : f.p.pair=true) (z : f.p.stack i=1) (e : W q u i=bez r (f.w i s)) :
    Z s*rate h.ok q f.k u i .W ≤ line r (f.wv i s) := by
  have m := a.2
  have c := q.load h.ok a
  have v := h.src a sg (.inr (.inr ⟨rfl,z⟩)) (h.boxO (by omega))
    (v := f.wx i s) (w := f.wz i s)
    (narrowOrder (opp sg) (h.boxO m) _ _) (fun nz => narrowOrder (opp sg) (h.zo _ a nz) _ _)
    (h.boxIn (by omega)) (h.wBand a sg e) (h.wNode a sg pair e)
  apply divide h.t c
  exact tr (eqle (by rw [rate]; exact lc (invE c.good) (Z s*q.source f.k u i 3) (by cring))) v

theorem zRate (n : f.p.stack i ≠ 0) (e : z u i=bez r ((f.stage i).z.side s)) :
    Z s*rate h.ok q f.k u i .N ≤ line r (f.zv i s) := by
  have m := a.2
  have v := h.src a sg (.inr (.inl ⟨rfl,n⟩)) (h.boxO (by omega)) (h.boxO m)
    (fun _ => flat _) (h.boxIn (by omega)) (h.boxIn m) (fixedBand e)
  apply cut Vp
  rw [rate,Params.node,if_neg (by simpa using n : ¬(f.p.stack i == 0)=true)]
  have eq (g : Edge) : line r (mapE (4*·) g)=Z 4*line r g := by simp only [mapE,line,ZM,mixMul]
  rw [Frame.zv,eq]
  exact lin (ml (nn four) v) (lc (invE Vp) (-(Z 4*Z s*q.source f.k u i 2)) (by cring))
end Enclosed

def choose (f : Frame) (i : Nat) (s : Int) : Layout.Kind → Edge
  | .X => f.xv i s
  | .N => f.zv i s
  | .Y => f.yv i s
  | .W => f.wv i s

def col (v : Bands) : Layout.Kind → Box
  | .X => v.x
  | .N => v.z
  | .Y => v.y
  | .W => v.w

structure Checked (f : Frame) (raw : Slab) (es : List Edge) : Prop where
  b : f.b=unpackK f.p f.k raw
  pv : pivots f.p=some f.d
  order : raw.all Box.ordered=true
  len : raw.size=Layout.off f.p f.p.n
  bounds : (raw.all fun v => -2*S < v.lo.low && v.hi.high < 2*S)=true
  arrays : Stored f (Pass.equations pv).1
  nodes : Inspect.Nodes f.p f.k f.b (f.p.n+1) es
  finalLoop : ∀ i, Stage f.p i → ∀ s, Sign s → f.Has es i s

theorem checked {raw : Slab} {es : List Edge} (ord : raw.all Box.ordered=true)
    (pass : slab p k raw=some es) :
    ∃ d pre post, Checked ⟨p,d,k,unpackK p k raw,pre,post⟩ raw es := by
  unfold slab at pass
  cases pv : pivots p with
  | none => rw [pv] at pass; contradiction
  | some d =>
    rw [pv] at pass
    obtain ⟨l,b,pre,post,g,z,u⟩ := Inspect.margins (Pass.equations pv).1 pass
    rw [Layout.initEq,Layout.sizes] at l
    exact ⟨d,pre,post,rfl,pv,ord,l,b,g,z,fun j a => u j a.1 a.2⟩

def edge (f : Frame) (j : Nat) (s : Int) :=
  let a := Layout.pin f.p f.p.n j
  choose f a.i s a.kind

namespace Checked
variable {raw : Slab} {es : List Edge} (c : Checked f raw es)
include c

theorem read (a : Stage f.p i) {d : Layout.Kind} (en : Layout.enabled f.p i d) :
    col (f.stage i) d = raw[Layout.index f.p i d]! := by
  rw [Frame.stage,c.b,Layout.read _ _ _ a.1 a.2]
  cases d <;> simp only [Layout.enabled] at en
  · rfl
  · simp [Layout.stage,col,Layout.index,en]
  · simp [Layout.stage,col,Layout.index,en]
  · simp [Layout.stage,col,Layout.index,Layout.pairZ,en.1,en.2]

theorem slot {j : Nat} (m : j<raw.size) :
    ∃ i d, Stage f.p i ∧ Layout.enabled f.p i d ∧ Layout.pin f.p f.p.n j=⟨i,d⟩ ∧
      col (f.stage i) d=raw[j] := by
  have w := m; rw [c.len] at w
  obtain ⟨i,d,a,b,h,e⟩ := Layout.covers w
  subst j
  exact ⟨i,d,⟨a,b⟩,h,(Layout.loc a b h).2,(c.read ⟨a,b⟩ h).trans (getElem!_pos raw _ m)⟩

theorem allEdges {j : Nat} (m : j<raw.size) (sg : Sign s) :
    gap (raw[j].side s) (2*f.p.m*s) (edge f j s) ∈ es := by
  obtain ⟨i,d,a,h,l,w⟩ := c.slot m
  rw [edge,l,← w]
  have g := c.finalLoop i a s sg
  cases d with
  | X => exact g.1
  | Y => exact (g.2 h).1
  | W => exact (g.2 h.1).2 h.2
  | N => exact c.nodes i a.1 (Nat.lt_succ_of_le a.2) h s sg

theorem atFace (h : Enclosed f q u r) {j : Nat} (m : j<raw.size) (sg : Sign s)
    (e : obs q j u=bez r (raw[j].side s)) :
    Z s*deriv h.ok q f.k u j ≤ line r (edge f j s) := by
  obtain ⟨i,d,a,g,l,w⟩ := c.slot m
  simp only [obs,l,← w] at e
  simp only [deriv,edge,l]
  cases d with
  | X => exact h.voltageFace a sg c.arrays e
  | Y => exact h.yRate a sg g e
  | W => exact h.wRate a sg g.1 g.2 e
  | N => exact h.zRate a sg g e

#print axioms allEdges
#print axioms atFace
end Checked
#print axioms checked
end Delay.Path.Circuit
