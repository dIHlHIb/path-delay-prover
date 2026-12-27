import GridDigits
import Circuit
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

def mix (r x y : R) := (1-r)*x+r*y
def bez (r : R) (f : Curve) := mix r (mix r (Z f.a) (Z f.b)) (mix r (Z f.b) (Z f.c))
def line (r : R) (e : Edge) := mix r (Z e.1) (Z e.2)
def band (r : R) (v : Box) (x : R) := In (bez r v.lo) (bez r v.hi) x
def pickV (r : R) (v : Box) (d : R) := mix d (bez r v.lo) (bez r v.hi)
abbrev UnitI := In 0 1
abbrev Sign (s : Int) := s= -1 ∨ s=1

theorem interpolate {x a b : R} (h : In a b x) : ∃ d, UnitI d ∧ mix d a b = x := by
  by_cases g : b ≤ a
  · have e := le_antisymm _ _ h.1 (tr h.2 g)
    exact ⟨0,⟨refl _,zero_le_one⟩,by unfold mix; rw [e]; cring⟩
  have p := sub_pos (not_le.mp g)
  refine ⟨(x-a)*inv (b-a),⟨mn (sub_nonneg h.1) (nz p),?_⟩,?_⟩
  · exact tr (mr (Flow.lower h.2 (refl a)) (nz p)) (eqle (invE p))
  unfold mix
  exact lc (invE p) (x-a) (by cring)

theorem limMix {x y z : Nat → R} {a b c : R} (m : Lim z c) (l : Lim x a) (h : Lim y b) :
    Lim (fun n => mix (z n) (x n) (y n)) (mix c a b) :=
  (limMul (limSub (limC 1) m) l).add (limMul m h)

theorem limBez {x : Nat → R} {t : R} (w : Lim x t) (f : Curve) :
    Lim (fun n => bez (x n) f) (bez t f) :=
  limMix w (limMix w (limC _) (limC _)) (limMix w (limC _) (limC _))

theorem limJ {g x z t : Nat → R} {a b c d : R} (u : Lim g a) (v : Lim x b)
    (w : Lim z c) (h : Lim t d) (s k : Int) :
    Lim (fun n => J s k (g n) (x n) (z n) (t n)) (J s k a b c d) := by
  have piece {y : Nat → R} {r : R} (m : Lim y r) :
      Lim (fun n => H (Z s*(g n+y n-V)-t n)) (H (Z s*(a+r-V)-d)) := by
    have l := limPos (limSub ((limSub (u.add m) (limC V)).smul (Z s)) h)
    exact limMul l l
  exact (limSub (piece w) (piece v)).smul _

theorem limCurrent {y : Nat → Local} {a : Local}
    (g : Lim (fun n => (y n).g) a.g) (x : Lim (fun n => (y n).x) a.x)
    (z : Lim (fun n => (y n).z) a.z) (h : ∀ j, Lim (fun n => (y n).th j) (a.th j))
    (t k : Int) (j : Nat) :
    Lim (fun n => (y n).current t k j) (a.current t k j) := by
  have d : Lim (fun n => (y n).upCurrent t k) (a.upCurrent t k) := by
    apply limJ g x _ (h 0)
    cases e : t == 1 <;> simp only [e,Bool.false_eq_true,↓reduceIte]
    · exact limC _
    exact z
  have e : Lim (fun n => (y n).downCurrent t k) (a.downCurrent t k) := by
    apply limJ g x _ (h 1)
    cases w : t == -1 <;> simp only [w,Bool.false_eq_true,↓reduceIte]
    · exact limC _
    exact z
  have p : Lim (fun n => (y n).parallel t k) (a.parallel t k) :=
    limJ (limC _) x (limC _) (h 3) _ _
  have q : Lim (fun n => (y n).partner t k) (a.partner t k) :=
    limJ (limC _) z (limC _) (h 2) _ _
  have T : Lim (fun n => (y n).total t k) (a.total t k) := by
    unfold Local.total
    cases w : t == 0 <;> simp only [w,Bool.false_eq_true,↓reduceIte]
    · exact p.add (d.add e)
    exact (limC _).add (d.add e)
  have N : Lim (fun n => (y n).internal t k) (a.internal t k) := by
    unfold Local.internal
    cases w : t == 1 <;> simp only [w,Bool.false_eq_true,↓reduceIte]
    · exact limSub q e
    exact limSub q d
  unfold Local.current
  by_cases w : j=2
  · simp only [if_pos w]; exact N
  simp only [if_neg w]
  by_cases r : j=3
  · simp only [if_pos r]; exact T.add N
  simp only [if_neg r]; exact T

theorem ZH (n : Int) : Z (hinge n) = H (Z n) := by
  unfold hinge sq H pos
  rw [ZM]
  by_cases p : 0 ≤ n
  · rw [Int.max_eq_right p,if_pos (znn p)]
  rw [Int.max_eq_left (by omega),Z0,if_neg (show ¬0 ≤ Z n from
    by have := zlt (show n < 0 by omega); rw [Z0] at this; exact this)]

theorem scaleH {A : R} (p : 0 < A) (x : R) : H (A*x) = A*A*H x := by
  have e : pos (A*x)=A*pos x := by
    unfold pos
    by_cases h : 0 ≤ x
    · rw [if_pos h,if_pos (mn (nn p) h)]
    have v := mul_lt_mul_left p (not_le.mp h)
    rw [mul_zero] at v
    rw [if_neg h,if_neg (not_le.mpr v),mul_zero]
  unfold H; rw [e]; cring

def weight (q : Bias) := Z (q.l+q.h) * (Z (q.a+q.b)*Z (q.a+q.b))
def fraction (a b : Int) := Z b*inv (Z (a+b))

theorem repJ (q : Bias) {g x z th : Int} {a b c d : R}
    (G : Z g = weight q*a) (X : Z x=weight q*b) (Y : Z z=weight q*c)
    (T : Z th=Z (q.l+q.h)*d) (s k : Int) :
    Z (q.injection s k g x z th) = weight q * weight q * J s k a b c d := by
  have p : 0 < weight q := mul_pos (zp q.weight) (mul_pos (zp q.total) (zp q.total))
  have w : Z q.V = weight q*V := by
    simp only [Bias.V,sq,ZM,weight,V]; cring
  have step {n : Int} {r : R} (h : Z n=weight q*r) :
      Z (hinge (s*(g+n-q.V)-th*sq (q.a+q.b))) =
        weight q*weight q*H (Z s*(a+r-V)-d) := by
    rw [ZH,← scaleH p,ZS,ZM,ZS,ZA,G,h,w,ZM,T]
    congr 1
    rw [sq,ZM]; unfold weight; cring
  rw [Bias.injection,ZM,ZS,step Y,step X]
  unfold J
  cring

#print axioms repJ
#print axioms limCurrent
end Delay.Path.Circuit
