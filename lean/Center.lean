import SplineSpeed
namespace Delay.Spline

def mid (a b : Int) := (a+b)/2
def center (b : Box) := b.lo.zip b.hi mid
def average (e : Edge) := mid e.1 e.2

-- Once the table runs out, hold each last endpoint constant.
def choose (bs : List Slab) (a : Ends) (k i : Nat) : Curve :=
  match bs with
  | [] => flat (average a[i]!)
  | b::xs =>
    match k with
    | 0 => center b[i]!
    | j+1 => choose xs (ends b) j i

theorem here {bs : List Slab} {b : Slab} {k : Nat} (h : bs[k]? = some b) (a : Ends) (i : Nat) :
    choose bs a k i = center b[i]! := by
  induction bs generalizing a k with
  | nil => simp at h
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst c; rfl
    | succ k => exact ih (by simpa using h : cs[k]? = some b) (ends c)

theorem done (bs : List Slab) (a : Ends) (k i : Nat) (le : bs.length ≤ k) :
    ∃ v, choose bs a k i = flat v := by
  induction bs generalizing a k with
  | nil => exact ⟨_,rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at le
    cases k with
    | zero => omega
    | succ k => exact ih (ends b) k (by omega)

theorem endsMean (b : Slab) (i : Nat) :
    (center b[i]!).c = average (ends b)[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h,getElem!_pos (ends b) i (by simpa [ends])]
    simp only [ends,Array.getElem_map]
    rfl
  rw [getElem!_neg b i h,getElem!_neg (ends b) i (by simp [ends]; omega)]
  rfl

theorem startsMean (b : Slab) (i : Nat) :
    (center b[i]!).a = average (starts b)[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h,getElem!_pos (starts b) i (by simpa [starts])]
    simp only [starts,Array.getElem_map]
    rfl
  rw [getElem!_neg b i h,getElem!_neg (starts b) i (by simp [starts]; omega)]
  rfl

variable {r : Margins} {w : Window} {bs : List Slab} {j : Nat} {a : Ends}

theorem beginMean (h : replay r w bs j a = true) (i : Nat) :
    (choose bs a 0 i).a = average a[i]! := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    rw [replay] at h
    split at h
    · rename_i v
      simp only [Bool.and_eq_true,step,beq_iff_eq] at v
      rw [v.1.1.1]
      exact startsMean b i
    contradiction

theorem equalEnds (h : replay r w bs j a = true) (k i : Nat) :
    (choose bs a k i).c = (choose bs a (k+1) i).a := by
  induction bs generalizing a j k with
  | nil => rfl
  | cons b bs ih =>
    rw [replay] at h
    split at h
    · cases k with
      | zero => exact (endsMean b i).trans (beginMean h i).symm
      | succ k => exact ih h k
    contradiction

def through (h : accepts r w a bs = true) : Spline :=
  ⟨choose bs a,equalEnds ((Bool.and_eq_true _ _).mp h).2⟩

theorem initial (h : accepts r w a bs = true) :
    AtKnot ((through h).wave.readings.trace 0 0) 0 a := by
  intro i hi
  obtain ⟨l,u⟩ := (through h).exactValue 0 i 1 0 (by decide) (by decide) (by decide)
  rw [l,u]
  have p := beginMean ((Bool.and_eq_true _ _).mp h).2 i
  rw [getElem!_pos a i hi] at p
  have order : a[i].1 ≤ a[i].2 := by
    have z := ((Bool.and_eq_true _ _).mp h).2
    cases bs with
    | nil =>
      simp only [accepts,replay,time,Bool.and_eq_true,decide_eq_true_eq,Int.natCast_zero,
        Int.zero_mul] at h
      omega
    | cons b bs =>
      rw [replay] at z
      split at z
      · rename_i v
        simp only [Bool.and_eq_true,step,beq_iff_eq] at v
        have e := v.1.1.1
        subst a
        have s : i < b.size := by simpa [starts] using hi
        have q := Array.all_eq_true.mp v.1.1.2 i s
        simp only [Box.ordered,Bool.and_eq_true,decide_eq_true_eq] at q
        simpa only [starts,Array.getElem_map] using q.1.1
      contradiction
  simp only [through,Curve.eval,p,average,mid,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.add_zero]
  omega

#print axioms here
#print axioms equalEnds
#print axioms initial
end Delay.Spline
