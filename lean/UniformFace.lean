import StepError
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {N k j : Nat} {u : Track} {A r : R}
  {raw : Slab} {s : Int} {es : List Edge}

theorem fitLimit (h : Trial ok q N u A) (hk : k<N) {t : Nat → R}
    (g : ∀ n, UnitI (t n)) (a : UnitI r) (l : Lim t r)
    (b : ∀ n, Fits q raw (t n) (u k (t n))) : Fits q raw r (u k r) := by
  intro i m
  have v := h.limit hk g a l i
  exact ⟨limLe (limBez l _) v (fun n => (b n i m).1),limLe v (limBez l _) (fun n => (b n i m).2)⟩

theorem noSlack {a b c d : R} (g : a≤b) (h : ∀ i : Nat, c+Z i*(b-a)≤d) : a=b := by
  apply Classical.byContradiction
  intro e
  obtain ⟨n,z⟩ := arch' (a := d-c) (sub_pos (lt_of_le_of_ne g e))
  apply z
  rw [← natZ]
  exact lin (h n) (by cring)

def works (q : Params p) (u : Track) (k : Nat) (raw : Slab) (j : Nat) (m : j<raw.size)
    (s : Int) (v : Edge) (L : Int) :=
  ∀ a b, 0<a → 0≤b → L≤a+b → Fits q raw (ratio b (a+b)) (u k (ratio b (a+b))) →
    Test p.m s (raw[j].side s) v L a b
      (obs q j (u k (ratio b (a+b)))) (obs q j (u k (ratio (b+1) (a+b))))

structure Miss (q : Params p) (u : Track) (k : Nat) (raw : Slab) (j : Nat) (m : j<raw.size)
    (s : Int) (v : Edge) (n : Nat) where
  L : Int
  a : Int
  b : Int
  big : den n≤L
  pa : 0<a
  pb : 0≤b
  fine : L≤a+b
  fits : Fits q raw (ratio b (a+b)) (u k (ratio b (a+b)))
  fail : ¬ Test p.m s (raw[j].side s) v L a b
      (obs q j (u k (ratio b (a+b)))) (obs q j (u k (ratio (b+1) (a+b))))

theorem uniformFace {f : Inspect.Frame} {ok : f.p.valid=true} {q : Params f.p}
    (c : Checked f raw es) (h : Trial ok q N u A) (hk : f.k<N)
    (m : j<raw.size) (sg : Sign s) :
    ∃ n : Nat, ∀ L : Int, den n≤L → works q u f.k raw j m s (edge f j s) L := by
  apply Classical.byContradiction
  intro bad
  let v := edge f j s
  have fail (n : Nat) : Nonempty (Miss q u f.k raw j m s v n) := by
    apply Classical.byContradiction
    intro z
    apply bad
    refine ⟨n,?_⟩
    intro L big a b pa pb fine fits
    exact Classical.byContradiction fun o => z ⟨⟨L,a,b,big,pa,pb,fine,fits,o⟩⟩
  let y n := Classical.choice (fail n)
  let t n := ratio (y n).b ((y n).a+(y n).b)
  have ti n : UnitI (t n) := (stepPos (y n).pa (y n).pb).1.left
  obtain ⟨i,r,ii,a,l⟩ := compact ti
  let w n := y (i n)
  let D n := (w n).a+(w n).b
  have big n : den n≤D n := by
    have g := (w n).big; have k := (w n).fine
    have := ii n; unfold D den at *; omega
  have seg n : Seg 0 1 ((t ∘ i) n) (ratio ((w n).b+1) (D n)) := (stepPos (w n).pa (w n).pb).1
  have fit := fitLimit (raw := raw) h hk (fun n => ti (i n)) a l (fun n => (w n).fits)
  have o := h.limit hk (fun n => ti (i n)) a l j
  have sc := h.secant hk a l seg big (fun n => (stepPos (w n).pa (w n).pb).2) j
  have z (l0 : Nat) :
      Z 2*line r v+1+Z l0*(Z s*bez r (raw[j].side s)-Z s*obs q j (u f.k r)) ≤
        Z (2*f.p.m)*(Z s*diff q j (auxiliary ok q f.k A (u f.k r))) := by
    have g := eventuallyLe
      ((((limMix l (limC (Z v.1)) (limC (Z v.2))).smul (Z 2)).add (limC 1)).add
        ((limSub ((limBez l (raw[j].side s)).smul (Z s)) (o.smul (Z s))).smul (Z l0)))
      (((sc.smul (Z s)).smul (Z (2*f.p.m))).add ((reciprocal big).smul (cost f.p.m v)))
    rw [mul_zero,add_zero] at g
    apply g
    refine ⟨l0,?_⟩
    intro n hn
    have zz : (l0:Int)≤(w n).L := by
      have e := (w n).big; unfold den at e; have := ii n; omega
    exact tr (add_le_add (refl _) (mr (zle zz) (sub_nonneg (sideR ((w n).fits j m) sg))))
      (nn (w n).fail)
  have eq := noSlack (sideR (fit j m) sg) z
  have ns : Z s ≠ 0 := by
    rcases sg with e | e <;> subst s <;> simp [ZN,Z1,ne_of_gt zero_lt_one]
    intro g; exact ne_of_gt zero_lt_one (lc g (-1) (by cring))
  have atF := c.atFace (c.enclosed h hk a fit) m sg (Fld.cancel ns eq)
  have worst := z 0
  rw [c.unclipped h hk a fit,Int.ofNat_zero,Z0,zero_mul,add_zero,ZM 2] at worst
  apply ltadd (Z 2*line r v) zero_lt_one
  apply tr worst
  rw [← physical ok q f.k (u f.k r) j (by rw [← c.len]; exact m)] at atF
  exact lin (ml (znn (by decide : (0:Int)≤2)) atF) (by unfold v; cring)

#print axioms uniformFace
end Delay.Path.Circuit
