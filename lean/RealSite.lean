import RealChannel
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {a b l h : Int} {p : Net} {i : Nat} {u v w : Box} {s : Int}
theorem mixE {r x y : R} (e : Z (a+b)*r=Z b) :
    Z (a+b)*mix r x y = Z a*x+Z b*y := by
  have f : Z (a+b)-Z b=Z a := by rw [ZA]; cring
  unfold mix
  rw [show Z (a+b)*((1-r)*x+r*y)=(Z (a+b)-Z (a+b)*r)*x+Z (a+b)*r*y by cring,e,f]

theorem bezE {r : R} (e : Z (a+b)*r=Z b) (f : Curve) :
    Z (f.eval a b)= Z (a+b)*Z (a+b)*bez r f := by
  have two : Z 2=1+1 := by rw [show (2:Int)=1+1 by decide,ZA,Z1]
  unfold bez
  rw [mul_assoc,mixE e,mul_add,mul_left_comm _ (Z a),mixE e,mul_left_comm _ (Z b),mixE e]
  simp only [Curve.eval,ZA,ZM,two]
  cring

theorem voltE {r d : R} (e : Z (a+b)*r=Z b) (f : Z (l+h)*d=Z h) (x : Box) :
    Z (voltage x l h a b)=Z (l+h)*(Z (a+b)*Z (a+b))*pickV r x d := by
  rw [voltage,ZA,ZM,ZM,bezE e,bezE e,pickV,mul_comm (Z (l+h)),mul_assoc _ (Z (l+h)),mixE f]
  cring

theorem supplyE (q : Bias) : Z q.V=weight q*V := by
  simp only [Bias.V,sq,ZM,weight,V]; cring

theorem boundE (q : Bias) {r : R} (e : Z (q.a+q.b)*r=Z q.b) (f : Edge) :
    Z (q.bound f)=weight q*weight q*(Z (100*S)*line r f) := by
  rw [Bias.units,Bias.unit,linear,sq,ZM,ZA (q.a*f.1),ZM q.a,ZM q.b]
  have m := mixE (x := Z f.1) (y := Z f.2) e
  unfold weight line
  rw [← m]
  simp only [ZM]
  cring

def Allowed (p : Net) (i j : Nat) := j=0 ∨ (j=2 ∧ p.stack i ≠ 0) ∨ (j=3 ∧ p.stack i=1)

theorem atSite (q : Site p i u v w) {A : Local} {r : R}
    (e : Z (q.q.a+q.q.b)*r=Z q.q.b)
    (G : Z (q.q.gate u)=weight q.q*A.g) (X : Z q.x=weight q.q*A.x)
    (Y : Z q.inner=weight q.q*A.z) (T : ∀ j, Z (q.t j)=Z (q.q.l+q.q.h)*A.th j)
    (sg : Sign s) {j : Nat} (a : Allowed p i j) :
    Z s*A.current (p.stack i) (strength i) j ≤ Z (100*S)*line r (flux p i s u v w j) := by
  let W := weight q.q
  let t := p.stack i
  let k := strength i
  have z : Z 0=W*0 := by rw [Z0,mul_zero]
  have E : Z q.q.V=W*V := supplyE _
  have Rl : Z q.onRail=W*Local.on t := by
    unfold Site.onRail Local.on t; split <;> assumption
  have U : Z q.drive=W*W*A.upCurrent t k := by
    apply repJ _ G X _ (T 0)
    unfold t; split <;> assumption
  have D : Z q.oppose=W*W*A.downCurrent t k := by
    apply repJ _ G X _ (T 1)
    unfold t; split <;> assumption
  have L : Z q.parallel=W*W*A.parallel t k := by
    apply repJ _ Rl X _ (T 3)
    unfold t; split <;> assumption
  have P : Z q.partner=W*W*A.partner t k := repJ _ Rl Y Rl (T 2) _ _
  have F : Z q.total=W*W*A.total t k := by
    rw [Site.total,ZA,ZA,U,D]
    unfold Local.total t
    split <;> simp only [Z0,L] <;> cring
  have Q : Z (q.partner-q.series)=W*W*A.internal t k := by
    rw [ZS,P,Site.series]
    unfold Local.internal t
    split <;> simp only [U,D] <;> cring
  have wp : 0 < W := mul_pos (zp q.q.weight) (mul_pos (zp q.q.total) (zp q.q.total))
  have transfer {n : Int} {f : Edge} {x : R} (m : s*n ≤ q.q.bound f)
      (g : Z n=W*W*x) : Z s*x ≤ Z (100*S)*line r f := by
    have b := zle m
    rw [ZM,g,boundE q.q e] at b
    apply cut (mul_pos wp wp)
    exact tr (eqle (show W*W*(Z s*x)=Z s*(W*W*x) by cring)) b
  rcases a with eq|⟨eq,g⟩|⟨eq,g⟩
  · subst j; exact transfer (q.outputFlux sg) F
  · subst j; exact transfer (q.nodeFlux g sg) Q
  subst j
  apply transfer (q.stackFlux g sg)
  rw [show q.total-q.series+q.partner=q.total+(q.partner-q.series) by omega,ZA,F,Q]
  change _ = W*W*(A.total t k+A.internal t k)
  cring

#print axioms bezE
#print axioms atSite
end Delay.Path.Circuit
