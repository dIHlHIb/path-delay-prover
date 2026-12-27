import RealSite
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {i j : Nat} {u v w : Box} {s : Int} {r g f b : R}

def opposite (x : R) (n : Nat) := den n-digit x n
theorem complement (x : R) (n : Nat) : opposite x n+digit x n=den n :=
  Int.sub_add_cancel _ _
theorem leftP (h : UnitI r) (n : Nat) : 0 ≤ opposite r n :=
  Int.sub_nonneg_of_le (digitRange h n).2
theorem weightsP (x : R) (n : Nat) : 0 < opposite x n+digit x n := by
  rw [complement]; exact denP _
theorem digitE (x : R) (n : Nat) :
    Z (opposite x n+digit x n)*sample x n=Z (digit x n) := by
  rw [complement,sample,mul_left_comm,meshE,mul_one]
def mixInt (n : Nat) (x : R) (l h : Int) := opposite x n*l+digit x n*h
theorem encl {x : R} {l h : Int} (n : Nat) (p : UnitI x) (o : l ≤ h) :
    den n*l ≤ mixInt n x l h ∧ mixInt n x l h ≤ den n*h := by
  have a := Int.mul_le_mul_of_nonneg_left o (leftP p n)
  have d := Int.mul_le_mul_of_nonneg_left o (digitRange p n).1
  unfold mixInt
  rw [← complement x n,Int.add_mul,Int.add_mul]
  omega

def grid (n : Nat) (t : UnitI r) (y : UnitI g) : Bias :=
  ⟨opposite r n,digit r n,opposite g n,digit g n,leftP t n,(digitRange t n).1,
   weightsP _ _,leftP y n,(digitRange y n).1,weightsP _ _⟩

theorem voltIn (n : Nat) (t : UnitI r) (y : UnitI g)
    (h : v.ordered=true) (p : UnitI f) :
    (grid n t y).within v (voltage v (opposite f n) (digit f n) (opposite r n) (digit r n)) := by
  simp only [Bias.within,grid,complement]
  apply encl n p
  simp only [Box.ordered,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := leftP t n
  have d := (digitRange t n).1
  exact Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left h.1.1 (Int.mul_nonneg a a))
    (Int.mul_le_mul_of_nonneg_left h.1.2 (Int.mul_nonneg (by omega) d)))
    (Int.mul_le_mul_of_nonneg_left h.2 (Int.mul_nonneg d d))

theorem density (t : UnitI r) (a : UnitI g) (m : UnitI f) (z : UnitI b)
    {T : Nat → Edge} {y : Nat → R}
    (ht : ∀ j, j < count p i → T j=thresh (p.g i).th[j]! ∧ UnitI (y j) ∧ (T j).1 ≤ (T j).2)
    (o : u.ordered=true) (ov : v.ordered=true) (ow : p.stack i ≠ 0 → w.ordered=true)
    (sg : Sign s) (allow : Allowed p i j) :
    let A : Local := ⟨pickV r u g,pickV r v f,pickV r w b,fun j => line (y j) (T j)⟩
    Z s*A.current (p.stack i) (strength i) j ≤ Z (100*S)*line r (flux p i s u v w j) := by
  let A (n : Nat) : Local := ⟨pickV (sample r n) u (sample g n),pickV (sample r n) v (sample f n),
    pickV (sample r n) w (sample b n),fun j => line (sample (y j) n) (T j)⟩
  have cv (x : Box) (v : R) : Lim (fun n => pickV (sample r n) x (sample v n)) (pickV r x v) :=
    limMix (digits v) (limBez (digits _) _) (limBez (digits _) _)
  have ce (x : R) (e : Edge) : Lim (fun n => line (sample x n) e) (line x e) :=
    limMix (digits x) (limC _) (limC _)
  dsimp only
  apply limLe ((limCurrent (y := A) (a := ⟨_,_,_,_⟩) (cv u g) (cv v f) (cv w b)
    (fun l => ce (y l) (T l)) (p.stack i) (strength i) j).smul (Z s))
    ((ce r _).smul _)
  intro n
  let q := grid n t a
  let D (l : Nat) := mixInt n (y l) (T l).1 (T l).2
  have test (l) (h : l < count p i) : q.threshold (p.g i).th[l]! (D l) := by
    obtain ⟨e,py,ord⟩ := ht l h
    have k := encl n py ord
    unfold D
    simp only [Bias.threshold,q,grid,complement]
    rw [e] at k ⊢
    exact k
  let W : Site p i u v w :=
    ⟨q,_,_,D,o,voltIn n t a ov m,fun h => voltIn n t a (ow h) z,test⟩
  apply atSite W (A := A n) (digitE _ _) _ _ _ _ sg allow
  · exact voltE (digitE _ _) (digitE _ _) _
  · have d := voltE (digitE r n) (digitE f n) v
    rw [complement f] at d
    simpa only [W,A,q,grid,weight,complement] using d
  · have d := voltE (digitE r n) (digitE b n) w
    simpa only [W,A,q,grid,weight,complement] using d
  intro l
  simp only [W,A,D,q,grid,line,mixInt,complement]
  have c := mixE (x := Z (T l).1) (y := Z (T l).2) (digitE (y l) n)
  rw [complement] at c
  rw [c,ZA,ZM,ZM]

theorem realFlux {A : Local} (t : UnitI r)
    (ht : ∀ j, j < count p i → range (thresh (p.g i).th[j]!) (A.th j))
    (o : u.ordered=true) (ov : v.ordered=true) (ow : p.stack i ≠ 0 → w.ordered=true)
    (G : band r u A.g) (X : band r v A.x) (Y : band r w A.z)
    (sg : Sign s) (allow : Allowed p i j) :
    Z s*A.current (p.stack i) (strength i) j ≤ Z (100*S)*line r (flux p i s u v w j) := by
  obtain ⟨g,hg,eg⟩ := interpolate G
  obtain ⟨f,hf,ef⟩ := interpolate X
  obtain ⟨b,hb,eb⟩ := interpolate Y
  let T (l : Nat) := thresh (p.g i).th[l]!
  have e (l) : ∃ d, UnitI d ∧ (l < count p i → line d (T l) = A.th l) := by
    by_cases h : l < count p i
    · obtain ⟨d,v,w⟩ := interpolate (ht l h)
      exact ⟨d,v,fun _ => w⟩
    exact ⟨0,⟨refl _,zero_le_one⟩,fun m => absurd m h⟩
  let y := fun l => (e l).choose
  have z := density t hg hf hb (T := T) (y := y) (fun l h =>
    ⟨rfl,(e l).choose_spec.1,ofZ (tr (ht l h).1 (ht l h).2)⟩) o ov ow sg allow
  simp only [pickV,eg,ef,eb] at z
  have eq (l) (h : l<count p i) : line (y l) (T l) = A.th l := (e l).choose_spec.2 h
  by_cases h : p.stack i = 0
  · have j0 : j=0 := by unfold Allowed at allow; omega
    subst j
    have t0 := eq 0 (by simp [count,h])
    have t1 := eq 1 (by simp [count,h])
    simp only [Local.current,Local.total,Local.upCurrent,Local.downCurrent,h,
      beq_self_eq_true,↓reduceIte,t0,t1,show ¬(0:Nat)=2 by decide,show ¬(0:Nat)=3 by decide] at z ⊢
    exact z
  have k (l) (h' : l<4) : line (y l) (T l) = A.th l := eq l (by simp [count,h,h'])
  simp only [Local.current,Local.total,Local.internal,Local.upCurrent,Local.downCurrent,
    Local.parallel,Local.partner,k 0 (by decide),k 1 (by decide),k 2 (by decide),k 3 (by decide)] at z ⊢
  exact z

#print axioms density
#print axioms realFlux
end Delay.Path.Circuit
