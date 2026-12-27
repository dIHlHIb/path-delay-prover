import SourceBounds
namespace Delay.Path.RowSystem.Sources
open Message
variable {p : Net} {d : Pivots} {q : RowSystem p} (u : Sources q)

def result (d : Pivots) (i : Nat) (s : Int) : Edge :=
  mapE (solve d.diag[i]!) (plus
    (plus (pick (u.currents i) s) (pick (u.forward d (i-1)) (-s)) (p.link i))
    (pick (u.reverseLine d (p.n-i)) (-s)) (p.link (i+1)))

theorem solveSigned (ok : pivots p = some d) {i : Nat} (a : 1 ≤ i) (b : i ≤ p.n)
    {s : Int} (hs : s = -1 ∨ s = 1) :
    s*q.y i ≤ u.Z*linear u.l u.r (u.result d i s) :=
  q.voltage ok a b u.pos u.left u.right (u.drive i a b s hs)
    (u.forwardBound ok _ (by omega) (-s) (by omega))
    (u.reverseBound ok _ (by omega) (-s) (by omega))

-- At the selected face, replace one or both adjacent sources by
-- sharper bounds. The next row can always reuse its outward message.
theorem priorFace (ok : pivots p = some d) {i : Nat} (h : i < p.n) {s : Int}
    (hs : s = -1 ∨ s = 1) {e : Edge}
    (face : s*q.H (i+1) ≤ q.A*S*u.Z*linear u.l u.r e) :
    (q.front (i+1)).cap u.Z u.l u.r s (mapE (solve d.left[i+1]!)
      (plus e (pick (u.forward d i) (-s)) (p.link (i+1)))) := by
  obtain ⟨a,b⟩ := q.frontPath ok i (by omega)
  exact adjacent q.pos u.pos u.left u.right
    (links (Pass.equations ok).1 (i+1) (by omega)) a (q.load _ (by omega) h)
    (q.frontStep ok i h b) face (u.forwardBound ok i (by omega) (-s) (by omega))

theorem nextFace (ok : pivots p = some d) {j : Nat} (h : j < p.n) {s : Int}
    (hs : s = -1 ∨ s = 1) {e : Edge}
    (face : s*q.H (p.n-j) ≤ q.A*S*u.Z*linear u.l u.r e) :
    (q.back (j+1)).cap u.Z u.l u.r s (mapE (solve d.right[p.n-j]!)
      (plus e (pick (u.reverseLine d j) (-s)) (p.link (p.n-j+1)))) := by
  obtain ⟨a,b⟩ := q.backPath ok j (by omega)
  have f := ((Pass.equations ok).2.2.2.2.2 (p.n-j) (by omega) (by omega)).1
  have c : Correction q.A (p.link (p.n-j+1)) (q.back j) (p.cap (p.n-j)) d.right[p.n-j]! :=
    .pivot _ (q.neighbor j b) f
  exact adjacent q.pos u.pos u.left u.right
    (links (Pass.equations ok).1 _ (by omega)) a (q.load _ (by omega) (by omega)) c
    face (u.reverseBound ok j (by omega) (-s) (by omega))

#print axioms solveSigned
#print axioms priorFace
#print axioms nextFace
end Delay.Path.RowSystem.Sources
