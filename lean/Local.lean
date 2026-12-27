import ClockTheorem
namespace Delay

-- Only require the affine bounds on the rows actually in this certificate.
noncomputable def localMargins (r : Margins) (rows : List Slab) : Margins := by
  classical
  exact fun k b => if rows[k]? = some b then r k b else none

theorem localReplay {r : Margins} {w : Window} {k : Nat} {xs bs : List Slab} {a : Ends}
    (size : xs.length=k) (ok : replay r w bs k a = true) :
    replay (localMargins r (xs++bs)) w bs k a = true := by
  induction bs generalizing k a xs with
  | nil => exact ok
  | cons b bs ih =>
    rw [replay] at ok ⊢
    split at ok
    · rename_i z
      have e : (xs++b::bs)[k]? = some b := by
        rw [← size,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
        rfl
      have j : step (localMargins r (xs++b::bs)) k a b = step r k a b := by
        unfold step localMargins
        rw [if_pos e]
      rw [j,if_pos z]
      have h := ih (xs := xs++[b]) (by simp [size]) ok
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
    · contradiction

theorem localAccept {r : Margins} {w : Window} {bs : List Slab} {a : Ends}
    (ok : accepts r w a bs = true) : accepts (localMargins r bs) w a bs = true := by
  simp only [accepts,Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,localReplay (xs := []) rfl ok.2⟩

namespace Path

theorem localDelay {p : Net} {a b : Int} {bs : List Slab} {v : Values} {x : Signal}
    (ok : p.valid = true)
    (pass : accepts (slab p) (window p a b) p.initial bs = true)
    (co : Coherent (v.trace 0 0))
    (maj : Majorants p.m (localMargins (slab p) bs) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 p.initial)
    (e : Reads x v p.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧
      a ≤ l ∧ h ≤ b ∧ RealBounds p f (lower p a) (upper p b) := by
  obtain ⟨f,l,h,t,c,u,w⟩ := enclosing (localAccept pass) co maj start e
  have g : Physical p (v.trace l h) (lower p a) (upper p b) := clockFromTicks ok ⟨u,w⟩
  exact ⟨f,l,h,t,c,u,w,realBounds ok c g⟩

#print axioms localDelay
end Path
#print axioms localReplay
#print axioms localAccept
end Delay
