import Tangent
namespace Delay

theorem homogeneous (f : Curve) (a b c : Int) :
    f.eval (c*a) (c*b) = c*c*f.eval a b := by
  simp only [Curve.eval,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

variable {k : Nat} {w : Slab} {t : Trace} {m : Int} {r : Margins}

theorem beginInside (start : AtKnot t k (starts w)) : inside t k w 1 0 := by
  intro i hi s sign
  have p := start i (by simpa [starts] using hi)
  simp only [starts,Array.getElem_map] at p
  rcases sign with rfl|rfl <;> simp [sideVal,Box.side,Curve.eval] <;> omega

theorem enlarge (h : Coherent t) {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : 0 < a+b) (c : Int) (pc : 0 < c) :
    inside t k w (c*a) (c*b) ↔ inside t k w a b := by
  constructor
  · intro z i hi s sign
    have d := (h k i a b s ha hb p sign c pc).1
    have l := z i hi s sign
    rw [homogeneous,Int.mul_left_comm s] at l
    have := Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le d l) (Int.le_of_lt (Int.mul_pos pc pc))
    omega
  intro z i hi s sign
  rw [homogeneous,Int.mul_left_comm s]
  exact Int.le_trans (h k i a b s ha hb p sign c pc).2
    (Int.mul_le_mul_of_nonneg_left (z i hi s sign) (Int.le_of_lt (Int.mul_pos pc pc)))

theorem interiorTube (h : Coherent t) (major : Majorants m r t)
    (start : AtKnot t k (starts w)) (order : w.all Box.ordered = true)
    {es : List Edge} (e : r k w = some es) (ok : ∀ f ∈ es, strict f = true) :
    Tube t k w := by
  obtain ⟨L,p,z⟩ := major.2 k w es order e
  have all (D : Int) (big : L ≤ D) (j : Nat) (le : (j:Int) ≤ D) :
      inside t k w (D-j) j := by
    induction j with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      have v := (enlarge (k := k) (w := w) h (a := 1) (b := 0) (by decide)
        (by decide) (by decide) D (by omega)).mpr (beginInside start)
      simpa using v
    | succ j ih =>
      have y := ih (by omega)
      intro i hi s sign
      obtain ⟨v,c,d⟩ := z (D-j) j (by omega) (by omega) (by omega) y i hi s sign
      rw [Int.ofNat_succ,show D-((j:Int)+1)=D-j-1 by omega]
      exact nextSide major.1 (by omega) (by omega) (by omega) (y i hi s sign) (ok _ c) d
  intro i hi a b ha hb hab
  have big := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a+b by omega) (Int.le_of_lt p)
  rw [Int.mul_one,Int.mul_add] at big
  have u := Int.mul_nonneg (Int.le_of_lt p) ha
  have d := Int.mul_nonneg (Int.le_of_lt p) hb
  have y := all _ big (L*b).toNat (by omega)
  rw [Int.toNat_of_nonneg d,Int.add_sub_cancel] at y
  have s := (enlarge h ha hb hab L p).mp y
  have l := s i hi (-1) (Or.inl rfl)
  have q := s i hi 1 (Or.inr rfl)
  simp [sideVal,Box.side] at l q
  omega

theorem faces (h : Coherent t) (major : Majorants m r t) : ODEstep r t := by
  intro k w es start order e bad
  apply Classical.byContradiction
  intro fail
  apply bad
  apply interiorTube h major start order e
  intro v mem
  have l : 0 < v.1 := by
    apply Int.lt_of_not_ge
    intro z
    exact fail ⟨v,mem,1,0,by decide,by decide,by decide,by omega⟩
  have u : 0 < v.2 := by
    apply Int.lt_of_not_ge
    intro z
    exact fail ⟨v,mem,0,1,by decide,by decide,by decide,by omega⟩
  simp [strict,l,u]

#print axioms enlarge
#print axioms interiorTube
#print axioms faces
end Delay
