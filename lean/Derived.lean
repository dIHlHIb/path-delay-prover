import Passage
namespace Delay

theorem hitFromReplay {m : Margins} {w : Window} {v : Values} {x : Signal}
    (ode : ODEstep m (v.trace 0 0)) (p : 0 < w.parts)
    (e : Reads x v w.out w.parts) {k : Nat} {a : Ends} {bs : List Slab}
    (start : AtKnot (v.trace 0 0) k a) (l : time w k < w.late)
    (ok : replay m w bs k a = true) : ∀ n, 0 < n → x.touch n (w.late*n) := by
  induction bs generalizing k a with
  | nil => simp only [replay,decide_eq_true_eq] at ok; omega
  | cons b bs ih =>
    rw [replay] at ok
    split at ok
    · rename_i s
      obtain ⟨t,u⟩ := Bool.and_eq_true _ _ |>.mp s
      obtain ⟨z,c⟩ := step_sound ode (joined _ _ _) start t
      by_cases lt : time w (k+1) < w.late
      · exact ih c lt ok
      simp only [event,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at u
      unfold time at l lt u
      rw [Int.ofNat_succ,Int.add_mul,Int.one_mul] at lt
      have d := u.2.resolve_left (by omega)
      have h := forced p e z u.1.1 (q := w.late-k*w.parts) (by omega) (by omega) d
      rwa [show k*w.parts+(w.late-k*w.parts)=w.late by omega] at h
    · contradiction

theorem certifiedFirst {m : Margins} {w : Window} {v : Values} {x : Signal}
    {a : Ends} {bs : List Slab}
    (ok : accepts m w a bs = true) (ode : ODEstep m (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 a) (e : Reads x v w.out w.parts) :
    ∃ (f : First x) (l h : Int), f.Round l h ∧ Passage (v.trace l h) w.out w.parts ∧
      w.early ≤ l ∧ h ≤ w.late := by
  have b := ok
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨⟨⟨p,hl⟩,_⟩,z⟩ := b
  have fin : Finite x := ⟨w.late,by omega,hitFromReplay ode p e start (by simpa [time]) z⟩
  obtain ⟨f⟩ := firstExists fin
  obtain ⟨l,h,d⟩ := f.round fin
  have g := f.passage p e d
  exact ⟨f,l,h,d,g,certificate (x := v.trace l h) (w := w) ode (joined v l h) g start ok⟩

namespace Path

theorem firstDelay {p : Net} {a b : Int} {data : String} {v : Values} {x : Signal}
    (ok : check p a b data = true)
    (ode : ODEstep (slab p) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 p.initial)
    (e : Reads x v p.out parts) :
    ∃ (f : First x) (l h : Int), f.Round l h ∧ Models p (v.trace l h) ∧
      a ≤ l ∧ h ≤ b ∧ Physical p (v.trace l h) (lower p a) (upper p b) := by
  have r := ((Bool.and_eq_true _ _).mp ok).2
  unfold validate at r
  split at r
  · contradiction
  obtain ⟨f,l,h,d,g,y,z⟩ := certifiedFirst (w := window p a b) r ode start e
  have m : Models p (v.trace l h) := ⟨ode,joined _ _ _,g,start⟩
  exact ⟨f,l,h,d,m,y,z,checked_delay ok m⟩

#print axioms firstDelay
end Path
#print axioms hitFromReplay
#print axioms certifiedFirst
end Delay
