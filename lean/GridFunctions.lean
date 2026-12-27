import GridLimit
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow

-- Constants are kept as integers until a real operation is required.
@[irreducible] def Z (j : Int) : R := Real.ofQ (Q.mk ⟨j,1,by decide⟩)
theorem Zeq (j : Int) : Z j=ic j := by
  cases j with
  | ofNat n =>
    change Z _=nc n
    rw [Z,← Real.ofQ_nc,Q.nc_mk]
    rfl
  | negSucc n =>
    change Z _= -nc (n+1)
    rw [Z,← Real.ofQ_nc,Q.nc_mk]
    rfl
theorem Z0 : Z 0 = 0 := by rw [Zeq,ic_zero]
theorem Z1 : Z 1 = 1 := by rw [Zeq,ic_one]
theorem ZA (i j : Int) : Z (i+j) = Z i+Z j := by simp only [Zeq,ic_add]
theorem ZS (i j : Int) : Z (i-j) = Z i-Z j := by simp only [Zeq,ic_sub]
theorem ZM (i j : Int) : Z (i*j) = Z i*Z j := by simp only [Zeq,ic_mul]
theorem ZN (i : Int) : Z (-i) = -Z i := by simp only [Zeq,ic_neg]
theorem natZ (n : Nat) : Z n = nc n := by rw [Zeq,nc_eq_ic]
theorem zp {a : Int} (p : 0 < a) : 0 < Z a := by
  have h := nc_pos (K := R) (show 0 < a.toNat by omega)
  rwa [← natZ,Int.toNat_of_nonneg (Int.le_of_lt p)] at h
theorem znn {a : Int} (p : 0 ≤ a) : 0 ≤ Z a := by
  have h := nc_nonneg (K := R) a.toNat
  rwa [← natZ,Int.toNat_of_nonneg p] at h
theorem zle {a b : Int} (p : a ≤ b) : Z a ≤ Z b :=
  le_of (znn (show 0 ≤ b-a by omega)) (ZS _ _).symm
theorem zlt {a b : Int} (p : a < b) : Z a < Z b :=
  lt_of (zp (show 0 < b-a by omega)) (ZS _ _).symm
theorem ofZ {a b : Int} (p : Z a ≤ Z b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  exact absurd p (zlt (show b < a by omega))

open Classical in
def pos (x : R) : R := if 0 ≤ x then x else 0

theorem posN (x : R) : 0 ≤ pos x := by
  unfold pos
  split
  · assumption
  exact refl _
theorem posUp (x : R) : x ≤ pos x := by
  unfold pos
  split
  · exact refl _
  · rename_i h; exact nn (not_le.mp h)
theorem posLe {x y : R} (a : x ≤ y) (b : 0 ≤ y) : pos x ≤ y := by
  unfold pos; split <;> assumption
theorem nonexp {x y d : R} (h : abs (x-y) ≤ d) : abs (pos x-pos y) ≤ d := by
  have q := tr (abs_nonneg _) h
  have step (a b : R) (s : abs (a-b) ≤ d) : pos a-pos b ≤ d := by
    have w := posLe (lin2 (tr (mag _) s) (posUp b) (c := b) (f := d+pos b) (e := a)
        (by cring)) (add_nonneg q (posN b))
    exact lin w (by cring)
  exact bound (step x y h) (lin (step y x (reverse h)) (by cring))

-- Clamp to [-A,A]. Applied only to arguments in the auxiliary existence problem.
def clip (A x : R) := A-pos (A-(-A+pos (x+A)))
theorem clipId {x A : R} (h : abs x ≤ A) : clip A x = x := by
  have l := tr (magN _) h
  have u := tr (mag _) h
  have w : 0 ≤ x+A := lin l (by cring)
  have z : 0 ≤ A-(-A+(x+A)) := lin u (by cring)
  unfold clip pos
  rw [if_pos w,if_pos z]
  cring
theorem clipBound (x : R) {A : R} (p : 0 ≤ A) : abs (clip A x) ≤ A := by
  unfold clip
  apply bound
  · exact le_of (posN _) (by cring)
  · exact lin (posLe (le_of (posN (x+A)) (e := pos (x+A))
      (a := A-(-A+pos (x+A))) (b := A+A) (by cring)) (add_nonneg p p)) (by cring)

variable {I : Type}
def Good (f : Vec I → R) :=
  ∃ B K : R, 0 ≤ B ∧ 0 ≤ K ∧ (∀ x, abs (f x) ≤ B) ∧
    ∀ {d x y}, 0 ≤ d → Near d x y → abs (f x-f y) ≤ K*d

variable {f g : Vec I → R}

theorem constant (a : R) : Good (I := I) (fun _ => a) :=
  ⟨abs a,0,abs_nonneg a,refl _,fun _ => refl _,fun _ _ => by rw [az,zero_mul]; exact refl _⟩
theorem clipped {A : R} (p : 0 ≤ A) (i : I) : Good (fun x => clip A (x i)) := by
  refine ⟨A,1,p,zero_le_one,fun x => clipBound _ p,?_⟩
  intro d x y _ h
  rw [one_mul]
  have v : abs ((x i+A)-(y i+A)) ≤ d := by
    rw [show x i+A-(y i+A)=x i-y i by cring]
    exact h i
  have t := nonexp v
  have k : abs ((A-(-A+pos (y i+A)))-(A-(-A+pos (x i+A)))) ≤ d := by
    rw [show A-(-A+pos (y i+A))-(A-(-A+pos (x i+A)))=pos (x i+A)-pos (y i+A) by cring]
    exact t
  unfold clip
  rw [show A-pos (A-(-A+pos (x i+A)))-(A-pos (A-(-A+pos (y i+A))))=
    pos (A-(-A+pos (y i+A)))-pos (A-(-A+pos (x i+A))) by cring]
  exact nonexp k

theorem Good.add (h : Good f) (j : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨A,K,a,k,F,H⟩ := h
  obtain ⟨B,L,b,l,G,J⟩ := j
  refine ⟨A+B,K+L,add_nonneg a b,add_nonneg k l,fun x => tri (F x) (G x) rfl,?_⟩
  intro d x y p w
  rw [add_mul]
  exact tri (H p w) (J p w) (by cring)

theorem Good.mul (h : Good f) (j : Good g) : Good (fun x => f x * g x) := by
  obtain ⟨A,K,a,k,F,H⟩ := h
  obtain ⟨B,L,b,l,G,J⟩ := j
  refine ⟨A*B,A*L+B*K,mn a b,add_nonneg (mn a l) (mn b k),?_,?_⟩
  · intro x; rw [abs_mul]; exact mul_le_mul (F x) (G x) (abs_nonneg _) a
  intro d x y p w
  have e := mul_le_mul (F x) (J p w) (abs_nonneg _) a
  have v := mul_le_mul (G y) (H p w) (abs_nonneg _) b
  rw [← abs_mul] at e v
  rw [add_mul,mul_assoc,mul_assoc]
  exact tri e v (by cring)

theorem Good.sub (h : Good f) (j : Good g) : Good (fun x => f x - g x) := by
  have v := h.add ((constant (-1)).mul j)
  simpa only [neg_mul,one_mul,sub_eq] using v

theorem Good.positive (h : Good f) : Good (fun x => pos (f x)) := by
  obtain ⟨A,K,a,k,F,H⟩ := h
  refine ⟨A,K,a,k,?_,fun p w => nonexp (H p w)⟩
  intro x
  rw [absP (posN _)]
  exact posLe (tr (mag _) (F x)) a

theorem finite {P : Nat → R → Prop} (n : Nat)
    (up : ∀ i a b, a ≤ b → P i a → P i b)
    (h : ∀ i, i < n → ∃ a, 0 ≤ a ∧ P i a) :
    ∃ a, 0 ≤ a ∧ ∀ i, i < n → P i a := by
  induction n with
  | zero => exact ⟨0,refl _,fun _ z => by omega⟩
  | succ n ih =>
    obtain ⟨a,p,m⟩ := ih (fun i g => h i (by omega))
    obtain ⟨b,q,v⟩ := h n (by omega)
    refine ⟨a+b,add_nonneg p q,?_⟩
    intro i g
    by_cases e : i=n
    · subst i; exact up _ _ _ (plusL _ p) v
    exact up _ _ _ (plusR _ q) (m i (by omega))

theorem regular {F : Field Nat} {n : Nat}
    (active : ∀ i, i < n → Good (fun x => F x i))
    (tail : ∀ i, n ≤ i → ∀ x, F x i=0) :
    ∃ B K, Regular F B K := by
  let P := fun i A => (∀ x, abs (F x i) ≤ A) ∧
    ∀ d x y, 0 ≤ d → Near d x y → abs (F x i-F y i) ≤ A*d
  have up : ∀ i a b, a ≤ b → P i a → P i b :=
    fun _ _ _ h g => ⟨fun x => tr (g.1 x) h,fun _ _ _ p w => tr (g.2 _ _ _ p w) (mr h p)⟩
  have H (i) (w : i<n) : ∃ a, 0 ≤ a ∧ P i a := by
    obtain ⟨a,b,p,q,L,J⟩ := active i w
    exact ⟨a+b,add_nonneg p q,fun x => tr (L x) (plusR _ q),
      fun _ _ _ z h => tr (J z h) (mr (plusL _ p) z)⟩
  obtain ⟨a,p,L⟩ := finite n up H
  have all (i) : P i a := by
    by_cases w : i<n
    · exact L i w
    have z := tail i (by omega)
    exact ⟨fun x => by rw [z, abs_zero]; exact p,fun d _ _ v _ => by
      rw [z,z,az]; exact mn p v⟩
  exact ⟨a,a,p,p,fun x i => (all i).1 x,fun p w i => (all i).2 _ _ _ p w⟩

#print axioms regular
#print axioms clipId
end Flow
