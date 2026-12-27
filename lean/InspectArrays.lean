import InspectBack
namespace Delay.Path.Inspect
variable {p : Net} {q : RowSystem p} {k : Nat} {b : Array Bands} {d : Pivots}
  {raw : Slab} {es : List Edge}

def Saved (u : q.Sources) (d : Pivots) (pre post : Messages) :=
  (∀ i, i ≤ p.n → pre[i]! = u.forward d i) ∧
  (∀ i, 1 ≤ i → i ≤ p.n+1 → post[i]! = u.reverseLine d (p.n+1-i))

theorem saved (u : q.Sources)
    (input : u.input = (initial p k).2.2[0]!)
    (f : ∀ i, 1 ≤ i → i ≤ p.n → drive p k (unpackK p k raw) i = u.currents i)
    (ok : inspect p d k raw = some es) :
    ∃ pre post zs, Saved u d pre post ∧ finish p d k (unpackK p k raw) pre post zs = some es := by
  obtain ⟨⟨zs,⟨curr,pre⟩⟩,fw,l⟩ := forwardPass p.n (d := d) (beginForward input)
    (by decide) (by omega) f
  obtain ⟨post,bw,r⟩ := backPass p.n (beginBackward l) (by omega)
  refine ⟨pre,post,zs,⟨fun i hi => l.2.2.2.1 i (by omega),
    fun i pi hi => r.2.2 i (by omega) hi⟩,?_⟩
  rw [eq] at ok
  unfold loops at ok
  dsimp only at ok
  rw [fw] at ok
  simp only [guard,Option.bind_eq_bind,Option.some_bind] at ok
  split at ok
  · split at ok
    · simp only [Option.pure_def,Option.some_bind,bw] at ok
      exact ok
    contradiction
  contradiction

def aligned (f : Snapshot q) (raw : Slab) :=
  let b := unpackK p f.k raw
  let box := boxes p b
  ∀ i, 1 ≤ i → i ≤ p.n →
    f.gate i = box[i-1]! ∧ f.output i = box[i]! ∧ f.node i = b[i]!.z

theorem matchesDrive (f : Snapshot q) (h : aligned f raw) (ok : p.valid = true)
    (i : Nat) (a : 1 ≤ i) (b : i ≤ p.n) :
    drive p f.k (unpackK p f.k raw) i = (f.sources ok).currents i := by
  obtain ⟨g,v,z⟩ := h i a b
  simp only [drive,signs,Snapshot.sources,Snapshot.currentAt,g,v,z]

def middle (p : Net) (d : Pivots) (i : Nat) (s : Int)
    (pre post : Messages) (u : Edge) :=
  mapE (solve d.diag[i]!) (plus
    (plus u (pick pre[i-1]! (-s)) (p.link i)) (pick post[i+1]! (-s)) (p.link (i+1)))

theorem checkedMessages (f : Snapshot q) (h : aligned f raw)
    (pv : pivots p = some d) (ok : inspect p d f.k raw = some es) :
    ∃ pre post zs, finish p d f.k (unpackK p f.k raw) pre post zs = some es ∧
      Saved (f.sources (Pass.equations pv).1) d pre post ∧
      ∀ i, 1 ≤ i → i ≤ p.n → ∀ s, s = -1 ∨ s = 1 →
      s*q.y i ≤ f.Z*linear f.a f.b (middle p d i s pre post (f.currentAt i s)) := by
  have v := (Pass.equations pv).1
  obtain ⟨pre,post,zs,msg,r⟩ := saved (f.sources v) rfl (matchesDrive f h v) ok
  refine ⟨pre,post,zs,r,msg,?_⟩
  intro i a b s hs
  rw [middle,msg.1 (i-1) (by omega),msg.2 (i+1) (by omega) (by omega),
    show p.n+1-(i+1)=p.n-i by omega]
  have z := f.voltage pv a b hs
  unfold RowSystem.Sources.result at z
  rw [show (f.sources (Pass.equations pv).1).currents i = signs (f.currentAt i) by rfl,
    RowSystem.Sources.atSign _ hs] at z
  exact z

#print axioms saved
#print axioms checkedMessages
end Delay.Path.Inspect
