import Contact
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {q : Params p} {u : Track} {N : Nat} {s : (wave q u).Speed p.out}
   {l h : Int} {rows : List Slab} {w : Window}

theorem reachesEnd {k : Nat} {M : Margins} {v : Ends}
    (h : replay M w rows k v=true) : w.late ≤ time w (k+rows.length) := by
  induction rows generalizing k v with
  | nil => exact of_decide_eq_true h
  | cons b bs ih =>
    rw [replay] at h
    split at h
    · rw [show k+(b::bs).length=k+1+bs.length by simp; omega]
      exact ih h
    contradiction

theorem endTick {M : Margins} {v : Ends} (h : accepts M w v rows=true) :
    w.late≤rows.length*w.parts := by
  have t := reachesEnd ((Bool.and_eq_true _ _).mp h).2
  simpa only [Nat.zero_add,time] using t

structure Pick (x : Signal) (f : First x) (N : Nat) (n : Int) where
  k : Nat
  b : Int
  lt : k<N
  lo : 0≤b
  hi : b≤parts*n
  atIndex : f.atGrid n=k*(parts*n)+b

theorem picks {x : Signal} (f : First x) (bound : f.Upper h) (last : h≤N*parts)
    (nz : 0<N) {n : Int} (pn : 0<n) : Nonempty (Pick x f N n) := by
  have d := Int.mul_pos (by decide : 0<parts) pn
  obtain ⟨k,b,l,m,e⟩ := Spline.locate _ _ (f.nonneg _ pn) d
  have z := Int.le_trans (bound _ pn) (Int.mul_le_mul_of_nonneg_right last (Int.le_of_lt pn))
  rw [Int.mul_assoc,e] at z
  have le : (k:Int)≤N := Int.le_of_mul_le_mul_right (by omega) d
  by_cases a : k<N
  · exact ⟨⟨k,b,a,l,by omega,e⟩⟩
  rw [show k=N by omega] at z e
  refine ⟨⟨N-1,parts*n,by omega,by omega,by omega,?_⟩⟩
  rw [e,show ((N-1:Nat):Int)=N-1 by omega,Int.sub_mul,Int.one_mul]
  omega

theorem realCuts {x : Signal} (f : First x) (c : f.Round l h)
    {d : Nat → Int} {y : Nat → R} {t : R} (big : ∀ n, den n≤d n)
    (lim : Lim y t) (eq : ∀ n, Z (d n)*y n=Z (f.atGrid (d n))) :
    In (Z l) (Z h) t := by
  have p n := Int.lt_of_lt_of_le (denP n) (big n)
  constructor
  · apply Classical.byContradiction
    intro bad
    obtain ⟨j,z⟩ := arch' (a := 1) (sub_pos (not_le.mp bad))
    rw [← natZ] at z
    have pj : 0<(j:Int) := by
      by_cases a : j=0
      · rw [a,Int.ofNat_zero,Z0,zero_mul] at z; exact absurd zero_le_one z
      omega
    obtain ⟨M,_,g⟩ := approach c _ pj
    apply z
    apply eventuallyLe ((limSub (limC _) lim).smul _) (limC _)
    refine ⟨M.toNat,?_⟩
    intro n hn
    have v := big n; unfold den at v
    have w := zle (g (d n) (by omega))
    simp only [ZM,ZS] at w
    apply cut (zp (p n))
    exact lin w (lc (eq n) (Z j) (by cring))
  apply limLe lim (limC _)
  intro n
  apply cut (zp (p n))
  rw [eq,mul_comm _ (Z h),← ZM]
  exact zle ((c.high h).mp (Int.le_refl _) _ (p n))

def FirstAt (p : Net) (u : Track) (N : Nat) (t : R) :=
  (∃ k r, k<N ∧ UnitI r ∧ t=stamp k r ∧ x (u k r) p.n=Z half) ∧
    ∀ i, i<N → ∀ r, UnitI r → Z half ≤ x (u i r) p.n → t≤stamp i r

theorem firstAt (ok : p.valid=true) (a : JoinedRun p N u) (f : First (signal s))
    (g : ∀ i, Slow 0 1 (u i) (Z s.L)) (c : f.Round l h)
    (last : h≤N*parts) (nz : 0<N) :
    ∃ t, FirstAt p u N t ∧ In (Z l) (Z h) t := by
  let z n := Classical.choice (picks f ((c.high h).mp (Int.le_refl _)) last nz (denP n))
  obtain ⟨k,o⟩ := GridChoice.pigeon (fun _ => True) (fun n => ⟨n,Nat.le_refl _,trivial⟩)
    (fun n => (z n).k) N (fun n _ => Nat.le_of_lt (z n).lt)
  let j n := (o n).choose
  have jj n : n≤j n := (o n).choose_spec.1
  have je n : (z (j n)).k=k := (o n).choose_spec.2.2
  have lt : k<N := by rw [← je 0]; exact (z (j 0)).lt
  let y n := ratio (z (j n)).b (parts*den (j n))
  have yn n : UnitI (y n) := ratioI (Int.mul_pos (by decide) (denP _)) (z _).lo (z _).hi
  obtain ⟨i,r,ii,t,b⟩ := compact yn
  let d n := den (j (i n))
  have big n : den n≤d n := by have := ii n; have := jj (i n); unfold d den; omega
  have dp n : 0<d n := denP _
  have eq n : f.atGrid (d n)=k*(parts*d n)+(z (j (i n))).b := by
    have v := (z (j (i n))).atIndex
    rw [je] at v; exact v
  have e n : Z (d n)*stamp k ((y ∘ i) n)=Z (f.atGrid (d n)) := by
    rw [eq]; exact stampE _ _ (dp n)
  have lim : Lim (fun n => stamp k ((y ∘ i) n)) (stamp k r) :=
    ((limC (Z k)).add b).smul _
  refine ⟨stamp k r,⟨⟨k,r,lt,t,rfl,?_⟩,?_⟩,realCuts f c big lim e⟩
  · have v := limSlow (g k) b t (fun n => yn (i n)) (2*p.n)
    have w n := nearHalf ok a f (dp n) (z _).lo (z _).hi (eq n)
    have m := reciprocal big
    have l1 := limLe (limSub (limC (Z half)) (m.smul (Z (2*(signal s).B)))) v (fun n => (w n).1)
    have l2 := limLe v ((limC (Z half)).add m) (fun n => (w n).2)
    rw [mul_zero,sub0] at l1; rw [add_zero] at l2
    exact le_antisymm _ _ l2 l1
  intro k' _ t' w hit
  apply limLe lim (limC _)
  intro n
  apply cut (zp (dp n))
  rw [e]; exact noLater ok a f g w hit (dp n)

#print axioms realCuts
#print axioms firstAt
end Delay.Path.Circuit
