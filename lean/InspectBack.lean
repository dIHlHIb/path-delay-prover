import InspectForward
namespace Delay.Path.Inspect
variable {p : Net} {q : RowSystem p} {d : Pivots} {u : q.Sources} {a : State}
  {post : Messages} {j : Nat}

def Backward (u : q.Sources) (d : Pivots) (j : Nat) (post : Messages) :=
  post.size = p.n+2 ∧
  (∀ i, 1 ≤ i → i ≤ p.n-j → post[i]! = u.currents i) ∧
  (∀ i, p.n-j < i → i ≤ p.n+1 → post[i]! = u.reverseLine d (p.n+1-i))

theorem beginBackward (h : Forward u d (p.n+1) a) : Backward u d 0 a.2.1 := by
  obtain ⟨_,len,z,_,post⟩ := h
  refine ⟨len,fun i hi l => post i hi (by omega),?_⟩
  intro i hi l
  rw [show i=p.n+1 by omega,Nat.sub_self,z]; rfl

theorem reverseStep (h : Backward u d j post) (hi : j < p.n) :
    Backward u d (j+1) (reverseUpdate p d j post) := by
  obtain ⟨sz,cur,msg⟩ := h
  refine ⟨by simp [reverseUpdate,Array.set!_eq_setIfInBounds,sz],?_,?_⟩
  · intro i pi le
    unfold reverseUpdate
    dsimp only
    rw [write (by omega : i < post.size),if_neg (by omega)]
    exact cur i pi (by omega)
  intro i pi le
  unfold reverseUpdate
  dsimp only
  rw [write (by omega : i < post.size)]
  split
  · rename_i e
    rw [cur (p.n-j) (by omega) (by omega),msg (p.n-j+1) (by omega) (by omega),
      show p.n+1-(p.n-j+1)=j by omega,show p.n+1-i=j+1 by omega]
    rfl
  exact msg i (by omega) le

theorem backPass (n : Nat) (h : Backward u d j post) (len : j+n=p.n) :
    ∃ out, forIn (List.range' j n) post
      (fun i m => some (ForInStep.yield (reverseUpdate p d i m))) = some out ∧
      Backward u d p.n out := by
  induction n generalizing post j with
  | zero =>
    rw [Nat.add_zero] at len
    exact ⟨post,rfl,len ▸ h⟩
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    exact ih (reverseStep h (by omega)) (by omega)

#print axioms beginBackward
#print axioms reverseStep
#print axioms backPass
end Delay.Path.Inspect
