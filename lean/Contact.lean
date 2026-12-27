import RealSpeed
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {q : Params p} {u : Track} {N : Nat} {r : R} {k : Nat}
    {s : (wave q u).Speed p.out} {n d : Int}
abbrev signal (s : (wave q u).Speed p.out) := s.signal parts (by decide)
def stamp (k : Nat) (r : R) := Z parts*(Z k+r)
theorem stampE (k : Nat) (b : Int) (pn : 0<n) :
    Z n*stamp k (ratio b (parts*n))=Z ((k:Int)*(parts*n)+b) := by
  have z := ratioE b (Int.mul_pos (by decide : 0<parts) pn)
  rw [ZM] at z
  rw [stamp,ZA,ZM,ZM]
  exact lc z 1 (by cring)

theorem localReading (ok : p.valid=true) (a : JoinedRun p N u) (s : (wave q u).Speed p.out)
    (k : Nat) (pn : 0<n) {b : Int} (l : 0≤b) (m : b≤parts*n) :
    (signal s).val n (k*(parts*n)+b)=floor (Z n*x (u k (ratio b (parts*n))) p.n) := by
  change floor (Z n*reading q u p.out _ _)=_
  rw [readClosed a _ _ k (Int.mul_pos (by decide : 0<parts) pn) l m,outputRead ok]

theorem roundLocal (pn : 0<n) (v : UnitI r) :
    ∃ b, 0≤b ∧ b≤parts*n ∧ ratio b (parts*n)≤r ∧ Z n*(r-ratio b (parts*n))≤1 := by
  let d := parts*n
  have p : 0<d := Int.mul_pos (by decide) pn
  let b := floor (Z d*r)
  have w := nn (zp p)
  have m : ratio b d≤r := cut (zp p) (by rw [ratioE _ p]; exact (floorSpec _).1)
  refine ⟨b,floorMax (by rw [Z0]; exact mn w v.1),ofZ (tr (floorSpec _).1
    (tr (ml w v.2) (eqle (mul_one _)))),m,?_⟩
  have e : n≤d := by unfold d parts; omega
  apply tr (mr (zle e) (sub_nonneg m))
  rw [sub_eq,mul_add,mul_neg,ratioE _ p]
  exact lin (nn (floorSpec (Z d*r)).2) (by unfold b; cring)

theorem noLater (ok : p.valid=true) (a : JoinedRun p N u) (f : First (signal s))
    (g : ∀ i, Slow 0 1 (u i) (Z s.L)) (v : UnitI r) (hit : Z half ≤ x (u k r) p.n)
    (pn : 0<n) : Z (f.atGrid n) ≤ Z n*stamp k r := by
  obtain ⟨b,l,m,w,z⟩ := roundLocal pn v
  have d := Int.mul_pos (by decide : 0<parts) pn
  have t := ratioI d l m
  have y := tr (mag _) (g k _ _ ⟨t.1,w,v.2⟩ (2*p.n))
  change x (u k r) p.n-x (u k (ratio b (parts*n))) p.n ≤ _ at y
  have e : (signal s).touch n (k*(parts*n)+b) := by
    rw [Signal.touch,localReading ok a s k pn l m]
    apply Int.le_trans (b := floor (Z n*x (u k (ratio b (parts*n))) p.n)+(s.L+1))
    · apply ofZ
      rw [ZM,ZA,ZA,Z1]
      exact lin2 (add_le_add (ml (nn (zp pn)) (add_le_add y hit)) (mr z (znn s.pos)))
        (nn (floorSpec (Z n*x (u k (ratio b (parts*n))) p.n)).2) (by cring)
    change _ ≤ _+2*(s.L+1)
    have := s.pos; omega
  apply tr (zle (f.least n _ pn (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) l) e))
  rw [← stampE k b pn]
  exact ml (nn (zp pn)) (ml (znn (by decide : 0≤parts)) (add_le_add (refl _) w))

theorem nearHalf (ok : p.valid=true) (a : JoinedRun p N u) (f : First (signal s))
    (pn : 0<n) {b : Int} (l : 0≤b) (m : b≤parts*n) (eq : f.atGrid n=k*(parts*n)+b) :
    let y := x (u k (ratio b (parts*n))) p.n
    Z half - Z (2*(signal s).B)*inv (Z n) ≤ y ∧ y ≤ Z half + inv (Z n) := by
  have e := f.contact n pn
  rw [eq,localReading ok a s k pn l m] at e
  generalize x (u k (ratio b (parts*n))) p.n=y at *
  have h := zle e.1; have w := zle e.2
  rw [ZN,ZS,ZM n half] at h
  rw [ZS,ZM,Z0] at w
  constructor
  · apply cut (zp pn)
    exact lin2 h (floorSpec (Z n*y)).1 (lc (invE (zp pn)) (Z (2*(signal s).B)) (by cring))
  apply cut (zp pn)
  exact lin2 w (nn (floorSpec (Z n*y)).2) (lc (invE (zp pn)) 1 (by cring))

#print axioms noLater
#print axioms nearHalf
end Delay.Path.Circuit
