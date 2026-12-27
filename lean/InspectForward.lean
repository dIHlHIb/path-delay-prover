import InspectPass
namespace Delay.Path.Inspect

theorem write {m : Messages} {i j : Nat} (h : j < m.size) (t : Both) :
    (m.set! i t)[j]! = if i=j then t else m[j]! := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ j (by simpa),Array.getElem_setIfInBounds h,
    getElem!_pos m j h]

variable {p : Net} {q : RowSystem p} {k : Nat} {b : Array Bands} {d : Pivots}
  {u : q.Sources} {a : State} {i : Nat}

def Forward (u : q.Sources) (d : Pivots) (i : Nat) (a : State) :=
  a.2.2.size=i ∧ a.2.1.size=p.n+2 ∧ a.2.1[p.n+1]! = zero ∧
  (∀ j, j < i → a.2.2[j]! = u.forward d j) ∧
  (∀ j, 1 ≤ j → j < i → a.2.1[j]! = u.currents j)

theorem beginForward (input : u.input = (initial p k).2.2[0]!) :
    Forward u d 1 (initial p k) := by
  refine ⟨rfl,by simp [initial],?_,?_,by intros; omega⟩
  · simp only [initial]
    rw [getElem!_pos _ (p.n+1) (by simp)]
    simp
  intro j h
  have : j=0 := by omega
  subst j; exact input.symm

theorem takeStep (h : Forward u d i a) (lo : 1 ≤ i) (hi : i ≤ p.n)
    (f : drive p k b i = u.currents i) :
    Forward u d (i+1) (update p d k b i a) := by
  obtain ⟨len,sz,z,pre,post⟩ := h
  simp only [Forward,update,Array.size_push,Array.set!_eq_setIfInBounds,
    Array.size_setIfInBounds,len,sz,true_and]
  simp only [← Array.set!_eq_setIfInBounds]
  refine ⟨?_,?_,?_⟩
  · rw [write (by omega : p.n+1 < a.2.1.size),if_neg (by omega),z]
  · intro j h
    by_cases l : j < i
    · rw [getElem!_pos _ j (by simp; omega),Array.getElem_push_lt (by omega : j < a.2.2.size)]
      have e := pre j l
      rw [getElem!_pos _ j (by omega)] at e
      exact e
    have e : j=i := by omega
    subst j
    have atEnd (v : Both) : (a.2.2.push v)[i]! = v := by
      rw [← len,getElem!_pos _ a.2.2.size (by simp),Array.getElem_push_eq]
    rw [atEnd,f,pre (i-1) (by omega)]
    cases i with
    | zero => omega
    | succ j => rfl
  intro j h l
  rw [write (by omega : j < a.2.1.size)]
  split
  · rename_i e; subst j; exact f
  exact post j h (by omega)

theorem forwardPass (n : Nat) (h : Forward u d i a) (lo : 1 ≤ i) (hi : i+n = p.n+1)
    (f : ∀ j, 1 ≤ j → j ≤ p.n → drive p k b j = u.currents j) :
    ∃ out, forIn (List.range' i n) a
      (fun j c => some (ForInStep.yield (update p d k b j c))) = some out ∧
      Forward u d (p.n+1) out := by
  induction n generalizing a i with
  | zero =>
    rw [Nat.add_zero] at hi
    exact ⟨a,rfl,hi ▸ h⟩
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    exact ih (takeStep h lo (by omega) (f _ lo (by omega))) (by omega) (by omega)

#print axioms beginForward
#print axioms takeStep
#print axioms forwardPass
end Delay.Path.Inspect
