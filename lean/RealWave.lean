import FieldRead
import Spline
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {N k i : Nat} {u : Track} {A : R}
variable {a b c d s : Int}

def ratio (n d : Int) := Z n*inv (Z d)
theorem ratioE (n : Int) (h : 0<d) : Z d*ratio n d=Z n := by
  unfold ratio; exact lc (invE (zp h)) (Z n) (by cring)
theorem ratioI (h : 0<d) (l : 0 ≤ b) (m : b ≤ d) : UnitI (ratio b d) := by
  refine ⟨mn (znn l) (nz (zp h)),cut (zp h) ?_⟩
  rw [ratioE _ h,mul_one]; exact zle m
theorem ratio0 (d : Int) : ratio 0 d=0 := by rw [ratio,Z0,zero_mul]
theorem ratio1 (h : 0<d) : ratio d d=1 := invE (zp h)

def reading (q : Params p) (u : Track) (i : Nat) (t d : Int) :=
  obs q i (u (t/d).toNat (ratio (t%d) d))
theorem readAt (q : Params p) (u : Track) (i k : Nat) (h : 0<d) (l : 0 ≤ b) (m : b<d) :
    reading q u i (k*d+b) d=obs q i (u k (ratio b d)) := by
  have e : ((k:Int)*d+b)/d=k ∧ ((k:Int)*d+b)%d=b :=
    (Int.ediv_emod_unique h).mpr ⟨by rw [Int.mul_comm,Int.add_comm],l,m⟩
  simp only [reading,e.1,e.2,show (k:Int).toNat=k by omega]

theorem readClosed (h : JoinedRun p N u) (q : Params p) (i k : Nat) (v : 0<d)
    (l : 0 ≤ b) (m : b≤d) :
    reading q u i (k*d+b) d=obs q i (u k (ratio b d)) := by
  by_cases g : b=d
  · subst b
    have z := readAt q u i (k+1) v (Int.le_refl _) v
    rw [Int.ofNat_succ,Int.add_mul,Int.one_mul,Int.add_zero,ratio0] at z
    rw [z,ratio1 v,h.join]
  exact readAt q u i k v l (by omega)

theorem readScale (q : Params p) (u : Track) (i : Nat) (t : Int) (ht : 0≤t)
    (h : 0<d) (pc : 0<c) : reading q u i (t*c) (d*c)=reading q u i t d := by
  obtain ⟨k,b,l,m,rfl⟩ := Spline.locate t d ht h
  have g := Int.mul_pos h pc
  rw [Int.add_mul,Int.mul_assoc (k:Int),readAt q u i k g
    (Int.mul_nonneg l (Int.le_of_lt pc)) (Int.mul_lt_mul_of_pos_right m pc),readAt q u i k h l m]
  apply congrArg (fun t => obs q i (u k t))
  apply Fld.cancel (ne_of_gt (zp g))
  rw [ratioE _ g,ZM,ZM,mul_comm (Z d),mul_assoc,ratioE _ h,mul_comm]
theorem same (q : Params p) (u : Track) (i : Nat) (t d j e : Int)
    (ht : 0≤t) (hd : 0<d) (hj : 0≤j) (he : 0<e) (eq : t*e=j*d) :
    reading q u i t d=reading q u i j e := by
  rw [← readScale q u i t ht hd he,← readScale q u i j hj he hd,eq,Int.mul_comm d e]

def ceil (x : R) := -floor (-x)
theorem floorLo {x : R} {n : Int} (h : x < Z n) : floor x < n := by
  by_cases w : floor x<n
  · exact w
  exact absurd (tr (zle (Int.le_of_not_gt w)) (floorSpec x).1) h
theorem floorZ (i : Int) : floor (Z i)=i := by
  have g := floorLo (n := i+1) (x := Z i) (by rw [ZA,Z1]; exact ltadd _ zero_lt_one)
  have := floorMax (refl (Z i)); omega
theorem ceilSpec (x : R) : x ≤ Z (ceil x) ∧ Z (ceil x) ≤ x+1 := by
  rw [ceil,ZN]
  exact ⟨lin (floorSpec (-x)).1 (by cring),lin (nn (floorSpec (-x)).2) (by cring)⟩

theorem refineFloor (x : R) (pc : 0<c) :
    c*floor x ≤ floor (Z c*x) ∧ floor (Z c*x)<c*(floor x+1) := by
  constructor
  · apply floorMax; rw [ZM]; exact ml (nn (zp pc)) (floorSpec _).1
  apply floorLo; rw [ZM,ZA,Z1]; exact mul_lt_mul_left (zp pc) (floorSpec _).2

def wave (q : Params p) (u : Track) : Wave where
  lo i t d n := floor (Z n*reading q u i t d)
  hi i t d n := ceil (Z n*reading q u i t d)
  ordered := by intros; exact ofZ (tr (floorSpec _).1 (ceilSpec _).1)
  refineLo := by
    intro i t d n j e c ht hd _ hj he pc eq
    rw [same q u i t d j e ht hd hj he eq,ZM,mul_assoc]
    exact refineFloor _ pc
  refineHi := by
    intro i t d n j e c ht hd _ hj he pc eq
    rw [same q u i t d j e ht hd hj he eq,ZM,mul_assoc,ceil,ceil,← mul_neg (Z c)]
    have v := refineFloor (-(Z n*reading q u i j e)) pc
    rw [Int.mul_add,Int.mul_one] at v
    rw [Int.mul_sub,Int.mul_neg,Int.mul_one]; omega
  tight := by
    intro i t d n _ _ _
    let x := Z n*reading q u i t d
    have e := floorMax (i := -(floor x+1)) (x := -x) (by
      rw [ZN,ZA,Z1]; exact lin (nn (floorSpec x).2) (by cring))
    change -floor (-x) ≤ floor x+1
    omega

abbrev trace (q : Params p) (u : Track) := (wave q u).readings.trace 0 0
theorem sideReading (h : JoinedRun p N u) (q : Params p) (k i : Nat) (ha : 0≤a)
    (hb : 0≤b) (pd : 0<a+b) (sg : Sign s) :
    sideVal (trace q u) k i a b s =
      ceil (Z (a+b)*Z (a+b)*(Z s*obs q i (u k (ratio b (a+b))))) := by
  simp only [sideVal,trace,Values.trace,Wave.readings,wave,readClosed h q i k pd hb (by omega),ZM]
  rcases sg with e|e <;> subst s <;>
    simp [ceil,ZN,Z1,one_mul,neg_mul,mul_neg,neg_neg]

theorem insideFits {raw : Slab} (h : JoinedRun p N u) (ha : 0≤a) (hb : 0≤b) (pd : 0<a+b)
    (g : inside (trace q u) k raw a b) :
    Fits q raw (ratio b (a+b)) (u k (ratio b (a+b))) := by
  intro j m
  have L (s : Int) (sg : Sign s) :
      Z s*obs q j (u k (ratio b (a+b))) ≤ Z s*bez (ratio b (a+b)) (raw[j].side s) := by
    have e := zle (g j m s sg)
    rw [sideReading h _ _ _ ha hb pd sg,ZM,bezE (ratioE _ pd),mul_left_comm (Z s)] at e
    exact cut (mul_pos (zp pd) (zp pd)) (tr (ceilSpec _).1 e)
  have z := L (-1) (.inl rfl)
  have w := L 1 (.inr rfl)
  simp only [Box.side,show ¬(-1:Int)>0 by decide,show (1:Int)>0 by decide,
    ↓reduceIte,ZN,Z1,one_mul] at z w
  exact ⟨lin z (by cring),w⟩

#print axioms wave
#print axioms sideReading
#print axioms insideFits
end Delay.Path.Circuit
