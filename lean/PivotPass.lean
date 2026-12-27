import ReplayK
namespace Delay.Path.Pass

abbrev Row := Array Edge
abbrev Back := MProd Row Row

def forward (p : Net) (i : Nat) (l : Row) : Option (ForInStep Row) :=
  if i == 1 then some (.yield (l.push (p.cap i)))
  else do
    let v ← reduce (p.cap i) (p.link i) l[i-1]!
    return .yield (l.push v)

def reverseStep (p : Net) (l : Row) (j : Nat) (b : Back) : Option (ForInStep Back) := do
  let i := p.n-j
  let r ← reduce (p.cap i) (p.link (i+1)) b.2[i+1]!
  let d ← reduce l[i]! (p.link (i+1)) b.2[i+1]!
  return .yield ⟨b.1.set! i d,b.2.set! i r⟩

def blank (p : Net) : Row := Array.replicate (p.n+2) (0,0)

def sweeps (p : Net) : Option Pivots := do
  guard p.valid
  let l ← forIn (List.range' 1 p.n) #[(0,0)] (forward p)
  let b ← forIn (List.range' 0 p.n) (MProd.mk (blank p) (blank p)) (reverseStep p l)
  match b with
  | ⟨d,r⟩ => return ⟨l,r,d⟩

theorem same (p : Net) : pivots p = sweeps p := by
  rw [pivotsEq]
  rfl

def Left (p : Net) (l : Row) :=
  ∀ i : Nat, 1 ≤ i → i < l.size →
    (if i == 1 then some (p.cap i) else reduce (p.cap i) (p.link i) l[i-1]!) = some l[i]!

def Right (p : Net) (l : Row) (b : Back) (start : Nat) :=
  b.1.size = p.n+2 ∧ b.2.size = p.n+2 ∧
  ∀ i : Nat, start < i → i ≤ p.n →
    reduce (p.cap i) (p.link (i+1)) b.2[i+1]! = some b.2[i]! ∧
    reduce l[i]! (p.link (i+1)) b.2[i+1]! = some b.1[i]!

theorem split {p : Net} {d : Pivots} (ok : pivots p = some d) :
    p.valid = true ∧
    forIn (List.range' 1 p.n) #[(0,0)] (forward p) = some d.left ∧
    forIn (List.range' 0 p.n) (MProd.mk (blank p) (blank p)) (reverseStep p d.left) = some ⟨d.diag,d.right⟩ := by
  rw [same] at ok
  unfold sweeps at ok
  cases e : p.valid <;> simp only [e,guard,↓reduceIte] at ok
  · contradiction
  cases f : forIn (List.range' 1 p.n) #[(0,0)] (forward p) with
  | none => rw [f] at ok; contradiction
  | some l =>
    simp only [f,pure_bind,Option.bind_eq_bind,Option.some_bind] at ok
    cases g : forIn (List.range' 0 p.n) (MProd.mk (blank p) (blank p)) (reverseStep p l) with
    | none => rw [g] at ok; contradiction
    | some b =>
      rw [g] at ok
      have z : (⟨l,b.2,b.1⟩ : Pivots) = d := Option.some.inj ok
      subst d
      exact ⟨rfl,rfl,g⟩

#print axioms same
#print axioms split
end Delay.Path.Pass
