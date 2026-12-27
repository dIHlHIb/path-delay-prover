import FaceProof
import Earliest
namespace Delay

-- A real time represented by the sample indices t(n)/n.
def FirstTouch (x : Signal) (f : First x) :=
  (∀ k : Int, 0 < k → ∃ N, 0 < N ∧ ∀ n m : Int, N ≤ n → N ≤ m →
    k*(f.atGrid n*m-f.atGrid m*n) < n*m) ∧
  (∀ n, 0 < n → -(2*x.B) ≤ x.val n (f.atGrid n)-n*half ∧ x.val n (f.atGrid n)-n*half ≤ 0) ∧
  First.Reaches x f.atGrid ∧
  ∀ t, First.Reaches x t → ∀ n : Int, 0 < n → ∃ N, ∀ m, N ≤ m → f.atGrid n*m ≤ t m*n

theorem actualHit {x : Signal} {f : First x} {l h : Int} (c : f.Round l h) :
    FirstTouch x f :=
  ⟨f.cauchy ((c.high _).mp (Int.le_refl _)),f.contact,f.reaches,fun _ => f.noEarlier⟩

theorem enclosing {m : Int} {r : Margins} {w : Window} {v : Values} {x : Signal}
    {a : Ends} {bs : List Slab}
    (ok : accepts r w a bs = true) (co : Coherent (v.trace 0 0))
    (maj : Majorants m r (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 a) (e : Reads x v w.out w.parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧
      w.early ≤ l ∧ h ≤ w.late := by
  obtain ⟨f,l,h,c,_,p,q⟩ := certifiedFirst ok (faces co maj) start e
  exact ⟨f,l,h,actualHit c,c,p,q⟩

namespace Path

theorem movingDelay {p : Net} {a b : Int} {data : String} {v : Values} {x : Signal}
    (ok : check p a b data = true)
    (co : Coherent (v.trace 0 0))
    (maj : Majorants p.m (slab p) (v.trace 0 0))
    (start : AtKnot (v.trace 0 0) 0 p.initial)
    (e : Reads x v p.out parts) :
    ∃ (f : First x) (l h : Int), FirstTouch x f ∧ f.Round l h ∧ Models p (v.trace l h) ∧
      a ≤ l ∧ h ≤ b ∧ Physical p (v.trace l h) (lower p a) (upper p b) := by
  obtain ⟨f,l,h,c,z⟩ := firstDelay ok (faces co maj) start e
  exact ⟨f,l,h,actualHit c,c,z⟩

#print axioms movingDelay
end Path
#print axioms actualHit
#print axioms enclosing
end Delay
