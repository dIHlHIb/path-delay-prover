import RowPaths
namespace Delay.Path.RowSystem
open Message
variable {p : Net} {d : Pivots} (q : RowSystem p) {i : Nat}

theorem atRow (ok : pivots p = some d) (a : 1 ≤ i) (b : i ≤ p.n) :
    Route (q.front (i-1)) (p.link i*q.A) (q.y (i-1)) (q.y i) ∧
    Route (q.back (p.n-i)) (p.link (i+1)*q.A) (q.y (i+1)) (q.y i) ∧
    Correction q.A (p.link i) (q.front (i-1)) (p.cap i) d.left[i]! ∧
    Correction q.A (p.link (i+1)) (q.back (p.n-i)) d.left[i]! d.diag[i]! := by
  have f := q.frontPath ok (i-1) (by omega)
  have g := q.backPath ok (p.n-i) (by omega)
  have l := q.frontStep ok (i-1) (by omega) f.2
  have r := q.neighbor (p.n-i) g.2
  rw [show i-1+1=i by omega] at f l
  rw [show p.n-(p.n-i)=i by omega] at g r
  exact ⟨f.1,g.1,l,.pivot _ r ((Pass.equations ok).2.2.2.2.2 i a b).2⟩

theorem diagonal (ok : pivots p = some d) (a : 1 ≤ i) (b : i ≤ p.n) :
    let m := center (q.front (i-1)) (q.back (p.n-i))
      (p.link i*q.A) (q.C i) (p.link (i+1)*q.A) (q.H i)
    0 < m.w ∧ 0 < m.d ∧ m.d*q.y i=m.h ∧ m.controls q.A d.diag[i]! := by
  obtain ⟨prev,next,l,r⟩ := q.atRow ok a b
  obtain ⟨pl,gl,_⟩ := along prev
  obtain ⟨pr,gr,_⟩ := along next
  have dom := q.dom (Pass.equations ok).1 a b
  obtain ⟨z,h,e⟩ := twoSided prev next dom (q.law i a b)
  exact ⟨z,h,e,centerCorrection q.pos (pivot gl pl) gl.1 (pivot gr pr) gr.1 (q.load i a b) l r⟩

theorem voltage {Z l r s : Int} {u v w : Edge}
    (ok : pivots p = some d) (a : 1 ≤ i) (b : i ≤ p.n)
    (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (drive : s*q.H i ≤ q.A*S*Z*linear l r u)
    (before : (q.front (i-1)).cap Z l r (-s) v)
    (after : (q.back (p.n-i)).cap Z l r (-s) w) :
    s*q.y i ≤ Z*linear l r (mapE (solve d.diag[i]!)
      (plus (plus u v (p.link i)) w (p.link (i+1)))) := by
  obtain ⟨prev,next,lc,rc⟩ := q.atRow ok a b
  have valid := (Pass.equations ok).1
  exact voltageBound q.pos pz pl pr (links valid i a) (links valid _ (by omega))
    prev next (q.dom valid a b) (q.law i a b) (q.load i a b) lc rc drive before after

#print axioms atRow
#print axioms diagonal
#print axioms voltage
end Delay.Path.RowSystem
