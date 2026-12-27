import RealWave
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {m a b s L y w : Int} {r X Y : R} {v : Edge}
def cost (m : Int) (v : Edge) := Z (2*m)+1+(Z v.1-Z v.2)
theorem slopeE (pd : 0<a+b) (v : Edge) :
    Z (slope a b v) = Z (a+b) * (Z 2*line (ratio b (a+b)) v) - (Z v.1-Z v.2) := by
  have d := mixE (a := a) (b := b) (x := Z v.1) (y := Z v.2) (ratioE b pd)
  rw [line,mul_left_comm _ (Z 2),d]
  simp only [slope,ZA,ZM,ZS,Z1]
  cring

theorem absorb {D M U W T F l c B d : R} (p : 0<D) (m : 0≤M)
    (z : 0≤l) (h : l≤D) (a : D*D*U ≤ d) (b : d ≤ D*D*U+1) (u : T ≤ D*D*W+1)
    (ineq : M*(D*(W-U))+(M+1+c)*inv D ≤ B+1+l*(F-U)) :
    D*(M*(T-d)) ≤ D*(D*B-c+D)+l*(D*D*F-d) := by
  have t := ml (mn (nn p) (nn p)) ineq
  have k : D*D*(M*(D*(W-U)))+D*(M+1+c) ≤ D*D*(B+1+l*(F-U)) :=
    tr (eqle (lc (invE p) (-D*(M+1+c)) (by cring))) t
  have e := ml (mn (nn p) m) (Flow.lower u a)
  exact lin2 (add_le_add k e) (add_le_add (ml z b) h) (by cring)

def Test (m s : Int) (f : Curve) (v : Edge) (L a b : Int) (x y : R) :=
  let D := Z (a+b)
  let r := ratio b (a+b)
  Z (2*m)*(Z s*(D*(y-x))) + cost m v*inv D ≤
    Z 2*line r v + 1 + Z L*(Z s*bez r f-Z s*x)

theorem roundedStep {f : Curve} (pm : 0<m) (pl : 0<L) (h : L≤a+b)
    (u : y=ceil (Z (a+b)*Z (a+b)*(Z s*X))) (g : w=ceil (Z (a+b)*Z (a+b)*(Z s*Y)))
    (z : Test m s f v L a b X Y) :
    (a+b)*(2*m*(w-y)) ≤ (a+b)*(slope a b v+(a+b))+L*(s*f.eval a b-y) := by
  have p := Int.lt_of_lt_of_le pl h
  subst y; subst w
  apply ofZ
  rw [ZM,ZM (2*m),ZS,ZA ((a+b)*_) _,ZM (a+b),ZA (slope a b v),slopeE p,ZM L,ZS,ZM s,bezE (ratioE _ p)]
  rw [mul_left_comm (Z s) (Z (a+b)*Z (a+b))]
  apply absorb (zp p) (znn (by omega)) (nn (zp pl)) (zle h)
    (ceilSpec _).1 (ceilSpec _).2 (ceilSpec _).2
  unfold Test cost at z
  exact lin z (by cring)

theorem stepPos (ha : 0<a) (hb : 0≤b) :
    Seg 0 1 (ratio b (a+b)) (ratio (b+1) (a+b)) ∧
      Z (a+b)*(ratio (b+1) (a+b)-ratio b (a+b))=1 := by
  have p : 0<a+b := by omega
  have w : Z (a+b)*(ratio (b+1) (a+b)-ratio b (a+b))=1 := by
    rw [sub_eq,mul_add,mul_neg,ratioE _ p,ratioE _ p,ZA,Z1]; cring
  refine ⟨⟨(ratioI p hb (by omega)).1,cut (zp p) ?_,(ratioI p (by omega : 0≤b+1) (by omega)).2⟩,w⟩
  rw [ratioE _ p,ratioE _ p]; exact zle (by omega)

#print axioms roundedStep
end Delay.Path.Circuit
