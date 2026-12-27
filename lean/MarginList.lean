import FaceLoop
namespace Delay.Path.Inspect
open Frame
variable {p : Net} {k i : Nat} {d : Pivots} {b : Array Bands} {s : Int}

def blank (ok : p.valid=true) : RowSystem p where
  A := 1
  C := fun j => (p.cap j).1
  y := fun _ => 0
  H := fun _ => 0
  pos := by decide
  load := by
    intro j h g
    simpa only [Within,Int.mul_one] using And.intro (Int.le_refl (p.cap j).1) (loads ok j h g).2.2.1
  law := by intros; simp

-- The pass identities are independent of voltages and of the point in
-- the slab. Instantiate the array invariant at zero weights.
def refs (ok : p.valid=true) (k : Nat) (b : Array Bands) : (blank ok).Sources where
  Z := 1
  l := 0
  r := 0
  input := (initial p k).2.2[0]!
  currents := drive p k b
  pos := by decide
  left := Int.le_refl _
  right := Int.le_refl _
  start := by intros; simp [blank,linear]
  stop := rfl
  drive := by intros; simp [blank,linear]

def Nodes (p : Net) (k : Nat) (b : Array Bands) (m : Nat) (es : List Edge) :=
  ∀ i, 1 ≤ i → i<m → p.stack i ≠ 0 → ∀ s, s= -1 ∨ s=1 → node p k b i s ∈ es

theorem nodePass (n : Nat) {a t : State} (start : Nodes p k b i a.1)
    (run : forIn (List.range' i n) a
      (fun j c => some (ForInStep.yield (update p d k b j c))) = some t) :
    Nodes p k b (i+n) t.1 := by
  induction n generalizing i a with
  | zero =>
    have h : some a=some t := run
    rw [← Option.some.inj h]; exact start
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons] at run
    rw [show i+n.succ=i+1+n by omega]
    apply ih (a := update p d k b i a) _ run
    intro j l g z s hs
    simp only [update]
    split
    · by_cases e : j=i
      · subst j; rcases hs with rfl|rfl <;> simp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (start j l (by omega) z _ hs))
    rename_i h
    have : i≠j := by intro e; subst j; simp [z] at h
    exact start j l (by omega) z _ hs

namespace Frame
variable (f : Frame)
def Has (es : List Edge) (i : Nat) (s : Int) :=
  gap (f.face i s) (2*f.p.m*s) (f.xv i s) ∈ es ∧
  (f.p.pair=true → gap (f.y i s) (2*f.p.m*s) (f.yv i s) ∈ es ∧
    (f.p.stack i=1 → gap (f.w i s) (2*f.p.m*s) (f.wv i s) ∈ es))

theorem hasStep (es : List Edge) (i : Nat) (s : Int) :
    f.Has (f.gaps i s es) i s ∧ ∀ x ∈ es, x ∈ f.gaps i s es := by
  unfold Has gaps
  split
  · split
    · simp; intros; right; right; right; assumption
    · rename_i h; simp at h; simp [h]; intros; right; right; assumption
  · rename_i h; simp [h]; intros; right; assumption

theorem transfer {l m : List Edge} (h : ∀ x ∈ l, x ∈ m) (g : f.Has l i s) :
    f.Has m i s :=
  ⟨h _ g.1,fun p => ⟨h _ (g.2 p).1,fun q => h _ ((g.2 p).2 q)⟩⟩

theorem stepEq (es : List Edge) (i : Nat) :
    f.run i es = some (.yield (f.gaps i 1 (f.gaps i (-1) es))) := by
  simp only [run,List.forIn_cons,one,Option.bind_eq_bind,Option.some_bind]
  rfl

theorem allGaps (n : Nat) {es out : List Edge}
    (h : forIn (List.range' i n) es f.run = some out) :
    (∀ x ∈ es, x ∈ out) ∧ ∀ j, i ≤ j → j < i+n → ∀ s, s= -1 ∨ s=1 → f.Has out j s := by
  induction n generalizing i es with
  | zero =>
    have e : some es=some out := h
    rw [← Option.some.inj e]
    exact ⟨fun _ h => h,by intros; omega⟩
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
      at h
    simp only [stepEq,Option.bind_eq_bind,Option.some_bind] at h
    obtain ⟨l,w⟩ := ih h
    obtain ⟨a,b⟩ := f.hasStep es i (-1)
    obtain ⟨c,d⟩ := f.hasStep (f.gaps i (-1) es) i 1
    refine ⟨fun x v => l _ (d _ (b x v)),?_⟩
    intro j m u s hs
    by_cases e : j=i
    · subst j; rcases hs with rfl|rfl
      · exact f.transfer l (f.transfer d a)
      exact f.transfer l c
    exact w _ (by omega) (by omega) _ hs
end Frame

theorem margins (ok : p.valid=true) {raw : Slab} {es : List Edge}
    (h : inspect p d k raw=some es) :
    let B := unpackK p k raw
    raw.size = p.initialK.size ∧ (raw.all fun f => -2*S < f.lo.low && f.hi.high < 2*S) = true ∧
    ∃ pre post, Saved (refs ok k B) d pre post ∧ Nodes p k B (p.n+1) es ∧
      ∀ i, 1 ≤ i → i ≤ p.n → ∀ s, s= -1 ∨ s=1 → Frame.Has ⟨p,d,k,B,pre,post⟩ es i s := by
  let b := unpackK p k raw
  let u := refs ok k b
  obtain ⟨⟨zs,⟨curr,pre⟩⟩,fw,l⟩ := forwardPass p.n (u := u) (k := k) (b := b)
    (d := d) (beginForward rfl) (by decide) (by omega) (by intros; rfl)
  obtain ⟨post,bw,r⟩ := backPass p.n (beginBackward l) (by omega)
  have z := nodePass (p := p) (k := k) (b := b) (d := d) (i := 1) p.n
    (a := initial p k) (by intro j a g; omega) fw
  rw [Nat.add_comm] at z
  rw [eq] at h
  unfold loops at h
  dsimp only at h
  unfold b at fw
  rw [fw] at h
  simp only [guard,Option.bind_eq_bind,Option.some_bind] at h
  split at h
  · rename_i g
    split at h
    · rename_i e
      simp only [Option.pure_def,Option.some_bind,bw] at h
      let f : Frame := ⟨p,d,k,b,pre,post⟩
      have v : finish f.p f.d f.k f.b f.pre f.post zs=some es := h
      rw [f.unfoldFinish] at v
      obtain ⟨a,t⟩ := f.allGaps _ v
      exact ⟨beq_iff_eq.mp ((Bool.and_eq_true _ _).mp g).1,e,pre,post,
        ⟨fun i hi => l.2.2.2.1 i (by omega),fun i pi hi => r.2.2 i (by omega) hi⟩,
        fun i pi hi w s hs => a _ (z i pi hi w s hs),fun i pi hi s hs =>
          t i pi (by change i<1+p.n; omega) s hs⟩
    contradiction
  contradiction
#print axioms margins
#print axioms Frame.allGaps
end Delay.Path.Inspect
