import RealFlux
import Tighten
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {r A B D x y : R} {d : Edge} {c : Int}

theorem Vp : 0 < V := zp (by decide : 0 < S)
theorem mixMono (t : UnitI r) {a b u v : R} (l : a ≤ u) (h : b ≤ v) :
    mix r a b ≤ mix r u v := add_le_add (ml (sub_nonneg t.2) l) (ml t.1 h)
theorem mixConst (r x : R) : mix r x x=x := by unfold mix; cring
theorem mixMul (r x y a : R) : a*mix r x y=mix r (a*x) (a*y) := by unfold mix; cring
theorem bezMono (t : UnitI r) {f g : Curve}
    (a : A*Z f.a ≤ B*Z g.a) (b : A*Z f.b ≤ B*Z g.b) (c : A*Z f.c ≤ B*Z g.c) :
    A*bez r f ≤ B*bez r g := by
  simp only [bez,mixMul]
  exact mixMono t (mixMono t a b) (mixMono t b c)

theorem bezMap (t : UnitI r) {f : Int → Int} (h : ∀ n, A*Z n ≤ B*Z (f n)) (g : Curve) :
    A*bez r g ≤ B*bez r (g.map f) := bezMono t (h _) (h _) (h _)
theorem lineMap (t : UnitI r) {f : Int → Int} (h : ∀ n, A*Z n ≤ B*Z (f n)) (g : Edge) :
    A*line r g ≤ B*line r (mapE f g) := by
  rw [line,line,mixMul,mixMul]; exact mixMono t (h _) (h _)
theorem scaleB (r : R) (f : Curve) (s : Int) :
    bez r (f.map (s * ·)) = Z s*bez r f := by simp only [bez,Curve.map,ZM,mixMul]
theorem addB (r : R) (f g : Curve) :
    bez r (f.zip g (·+·)) = bez r f+bez r g := by simp only [bez,Curve.zip,ZA,mix]; cring
theorem subB (r : R) (f g : Curve) :
    bez r (f.zip g (·-·)) = bez r f-bez r g := by simp only [bez,Curve.zip,ZS,mix]; cring
theorem flatB (r : R) (i : Int) : bez r (flat i)=Z i := by simp only [bez,flat,mixConst]
theorem intUp (n : Int) (h : 0 < c) : Z n ≤ Z c*Z (up n c) := by
  rw [← ZM,Int.mul_comm]; exact zle (rounded h)
theorem dotR (c n : Int) : Z c*Z n ≤ V*Z (dot c n) := by
  rw [← ZM]; exact intUp _ (by decide : 0 < S)
theorem intervalLinear (h : range d D) {y : R}
    (l : Z d.1*y ≤ B) (u : Z d.2*y ≤ B) : D*y ≤ B := by
  rcases le_total 0 y with p|p
  · exact tr (mr h.2 p) u
  exact tr (lin (mr h.1 (neg_nonneg p)) (by cring)) l
theorem endpoints {P : Int → Prop} (h : range d D)
    (f : ∀ i, Within d i 1 → P i) : P d.1 ∧ P d.2 := by
  have m := ofZ (tr h.1 h.2)
  exact ⟨f _ (by simp [Within,m]),f _ (by simp [Within,m])⟩
theorem timesR (h : range d D) (n : Int) : D*Z n ≤ V*Z (times d n) := by
  have z (i : Int) (g : Within d i 1) : Z i*Z n ≤ V*Z (times d n) := by
    have f := zle (timesPoint (by decide) g n)
    rwa [Int.one_mul,ZM,ZM] at f
  exact intervalLinear h (endpoints h z).1 (endpoints h z).2
theorem solveR (p : 0 < d.1) (h : range d D) (n : Int) :
    V*Z n ≤ D*Z (solve d n) := by
  have z (i : Int) (g : Within d i 1) : Z i*(-Z (solve d n)) ≤ -(V*Z n) := by
    have f := zle (solvePoint p (ofZ (tr h.1 h.2)) (by decide) g n)
    rw [Int.one_mul,ZM,ZM] at f
    exact lin f (by unfold V; cring)
  exact lin (intervalLinear h (endpoints h z).1 (endpoints h z).2) (by cring)

theorem plusRhs (t : UnitI r) (a b : Edge) (c : Int) :
    V*line r a+Z c*line r b ≤ V*line r (plus a b c) := by
  have g := lineMap t (dotR c) b
  exact lin g (by simp only [line,plus,ZA,mapE,mix]; cring)

theorem reduceR {a b : Edge} {X : R} (h : range a D)
    (prev : c ≠ 0 → range b X ∧ 0 < X) (ok : reduce a c b=some d) :
    0 < d.1 ∧ range d (D-Z c*Z c*inv X) := by
  by_cases e : c=0
  · subst c
    simp [reduce,guard] at ok
    split at ok
    · rename_i g
      have v : a=d := Option.some.inj ok
      subst d
      rw [Z0,zero_mul,zero_mul,sub0]
      exact ⟨g.1,h⟩
    contradiction
  have f : 0 < b.1 ∧ b.1 ≤ b.2 ∧
      0 < a.1-up (c*c) b.1 ∧ a.1-up (c*c) b.1 ≤ a.2+up (-c*c) b.2 ∧
      (a.1-up (c*c) b.1,a.2+up (-c*c) b.2) = d := by
    simp [reduce,guard,e] at ok
    split at ok <;> simp_all <;> split at ok <;> simp_all <;> cases ok
  obtain ⟨p,q,l,_,rfl⟩ := f
  obtain ⟨w,v⟩ := prev e
  have g (i : Int) (z : Within b i 1) :
      Z (c*c) ≤ Z i*Z (up (c*c) b.1) ∧ -Z (c*c) ≤ Z i*Z (up (-c*c) b.2) := by
    obtain ⟨x,y⟩ := correction p q (by decide) z c
    rw [Int.mul_one,Int.mul_comm (up _ _)] at x y
    exact ⟨by rw [← ZM]; exact zle x,by rw [← ZN,← ZM]; exact zle y⟩
  have L := endpoints w g
  have re {a z : R} (f : a ≤ Z b.1*z) (j : a ≤ Z b.2*z) : a*inv X ≤ z := by
    have k := intervalLinear (y := -z) (B := -a) w (lin f (by cring)) (lin j (by cring))
    exact tr (mr (lin k (c := a) (d := X*z) (by cring)) (nz v)) (eqle (lc (invE v) z (by cring)))
  refine ⟨l,?_⟩
  simp only [range,In,ZS,ZA,ZM] at *
  exact ⟨lin2 h.1 (re L.1.1 L.2.1) (by cring),lin2 h.2 (re L.1.2 L.2.2) (by cring)⟩

#print axioms reduceR
#print axioms solveR
#print axioms timesR
end Delay.Path.Circuit
