import PivotLeft
namespace Delay.Path.Pass
variable {p : Net} {l : Row} {b out : Back} {i j : Nat} {r d : Edge}

theorem setAt {a : Row} (hi : i < a.size) (v : Edge) : (a.set! i v)[i]! = v := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ i (by simpa),Array.getElem_setIfInBounds hi,
    if_pos rfl]

theorem untouched {a : Row} (h : i < j) (le : j < a.size) (v : Edge) :
    (a.set! i v)[j]! = a[j]! := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ j (by simpa),Array.getElem_setIfInBounds le,
      if_neg (by omega),getElem!_pos a j le]

theorem earlier (h : Right p l b i) (pi : 0 < i) (hi : i ≤ p.n)
    (f : reduce (p.cap i) (p.link (i+1)) b.2[i+1]! = some r)
    (g : reduce l[i]! (p.link (i+1)) b.2[i+1]! = some d) :
    Right p l ⟨b.1.set! i d,b.2.set! i r⟩ (i-1) := by
  obtain ⟨a,c,h⟩ := h
  refine ⟨by simp [Array.set!_eq_setIfInBounds,a],by simp [Array.set!_eq_setIfInBounds,c],?_⟩
  intro j hj le
  dsimp only
  rw [untouched (by omega : i < j+1) (by omega : j+1 < b.2.size)]
  by_cases e : i=j
  · subst j
    rw [setAt (by omega : i < b.2.size),setAt (by omega : i < b.1.size)]
    exact ⟨f,g⟩
  rw [untouched (by omega : i < j) (by omega : j < b.2.size),
      untouched (by omega : i < j) (by omega : j < b.1.size)]
  exact h j (by omega) le

theorem rightPass (n : Nat) (len : j+n = p.n) (h : Right p l b n)
    (ok : forIn (List.range' j n) b (reverseStep p l) = some out) : Right p l out 0 := by
  induction n generalizing b j with
  | zero =>
    have e : b = out := Option.some.inj ok
    subst out; exact h
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons] at ok
    have q : p.n-j = n+1 := by omega
    simp only [reverseStep,q,Option.bind_eq_bind] at ok
    cases f : reduce (p.cap (n+1)) (p.link (n+1+1)) b.2[n+1+1]! with
    | none => rw [f] at ok; contradiction
    | some v =>
      rw [f,Option.some_bind] at ok
      cases g : reduce l[n+1]! (p.link (n+1+1)) b.2[n+1+1]! with
      | none => rw [g] at ok; contradiction
      | some d =>
        rw [g] at ok
        exact ih (by omega : j+1+n=p.n) (earlier h (by omega) (by omega) f g) ok

theorem equations {d : Pivots} (ok : pivots p = some d) :
    p.valid = true ∧ d.left.size=p.n+1 ∧ Left p d.left ∧ Right p d.left ⟨d.diag,d.right⟩ 0 := by
  obtain ⟨v,f,g⟩ := Pass.split ok
  have a : Left p #[(0,0)] := by
    intro i u h
    simp at h
    omega
  obtain ⟨c,h⟩ := leftPass (i := 1) p.n rfl a f
  exact ⟨v,by omega,h,rightPass p.n (by omega : 0+p.n=p.n)
    ⟨by simp [blank],by simp [blank],by intros; omega⟩ g⟩

#print axioms earlier
#print axioms rightPass
#print axioms equations
end Delay.Path.Pass
