import PivotPass
namespace Delay.Path.Pass
variable {p : Net} {l r : Row} {i : Nat} {v : Edge}

theorem old (h : i < l.size) (t : Edge) : (l.push t)[i]! = l[i]! := by
  rw [getElem!_pos _ i (by simp; omega),getElem!_pos l i h,Array.getElem_push_lt h]

theorem extend (h : Left p l) (hi : i = l.size)
    (eq : (if i == 1 then some (p.cap i) else reduce (p.cap i) (p.link i) l[i-1]!) = some v) :
    Left p (l.push v) := by
  intro k hk le
  rw [Array.size_push] at le
  rw [old (by omega : k-1 < l.size)]
  by_cases e : i=k
  · subst k
    have f : (l.push v)[i]! = v := by
      rw [hi,getElem!_pos _ l.size (by simp),Array.getElem_push_eq]
    rw [f]; exact eq
  rw [old (by omega : k < l.size)]
  exact h k hk (by omega)

theorem leftPass (n : Nat) (hi : i = l.size) (h : Left p l)
    (ok : forIn (List.range' i n) l (forward p) = some r) :
    r.size = i+n ∧ Left p r := by
  induction n generalizing l i with
  | zero =>
    have e : l = r := Option.some.inj ok
    subst r
    exact ⟨hi.symm,h⟩
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons] at ok
    have step (v : Edge) (eq : (if i == 1 then some (p.cap i)
        else reduce (p.cap i) (p.link i) l[i-1]!) = some v)
        (go : forIn (List.range' (i+1) n) (l.push v) (forward p) = some r) :
        r.size = i+n.succ ∧ Left p r := by
      have z := ih (by simp [hi] : i+1 = (l.push v).size) (extend h hi eq) go
      exact ⟨by omega,z.2⟩
    unfold forward at ok
    split at ok
    · rename_i a
      apply step (p.cap i) (by rw [if_pos a])
      exact ok
    rename_i a
    cases b : reduce (p.cap i) (p.link i) l[i-1]! with
    | none => rw [b] at ok; contradiction
    | some v =>
      rw [b] at ok
      exact step v (by rw [if_neg a]; exact b) ok

#print axioms extend
#print axioms leftPass
end Delay.Path.Pass
