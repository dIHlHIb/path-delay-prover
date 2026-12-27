import Layout
namespace Delay.Path.Layout

theorem getOld {α : Type} [Inhabited α] {a : Array α} {j : Nat} (x : α) (h : j<a.size) :
    (a.push x)[j]! = a[j]! := by
  rw [getElem!_pos _ j (by simp; omega),Array.getElem_push_lt h,getElem!_pos _ j h]
theorem getLast {α : Type} [Inhabited α] {a : Array α} {j : Nat} (x : α) (h : j=a.size) :
    (a.push x)[j]! = x := by
  subst j; rw [getElem!_pos _ _ (by simp),Array.getElem_push_eq]

theorem getPush {a : Ends} {j : Nat} (x : Edge) :
    (a.push x)[j]! = if j=a.size then x else a[j]! := by
  by_cases e : j=a.size
  · rw [if_pos e,getLast _ e]
  rw [if_neg e]
  by_cases h : j<a.size
  · exact getOld _ h
  rw [getElem!_neg _ _ (by simp; omega),getElem!_neg a j h]

variable {p : Net} {i n j : Nat} {c : Kind}
theorem knot (l : 1 ≤ i) (u : i ≤ n) (h : enabled p i c) :
    (initialAt p n)[index p i c]! = (initial p i c,initial p i c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [initialAt]
    by_cases a : i ≤ n
    · have g := (loc l a h).1
      rw [← sizes] at g
      unfold push
      dsimp only
      split <;> split <;> split <;> simp only [getPush,Array.size_push,ih a] <;>
        repeat' first | rfl | rw [if_neg (by omega)]
    rw [show n+1=i by omega]
    have S : start p i=(initialAt p n).size := by rw [sizes,start,show i-1=n by omega]
    cases c <;> simp only [enabled] at h <;>
      simp only [push,index,initial,iy,iz,iw,S,pairZ]
    all_goals
      by_cases y : p.pair=true <;> by_cases t : p.stack i=1 <;> by_cases z : p.stack i=0 <;>
        try omega
    all_goals simp [y,z,t,initZ,getPush] at h ⊢ <;> try contradiction
    all_goals repeat' first | rfl | rw [if_neg (by omega)] | rw [if_pos (by omega)]
    all_goals omega

def stage (p : Net) (b : Slab) (i : Nat) : Bands :=
  ⟨b[start p i]!,if p.pair then b[iy p i]! else ground,
    if p.stack i != 0 then b[iz p i]! else ground,
    if pairZ p i then b[iw p i]! else ground⟩

def collect (p : Net) (k : Nat) (b : Slab) : Nat → Array Bands
  | 0 => #[{ x := ramp p.m k }]
  | i+1 => (collect p k b i).push (stage p b (i+1))
abbrev Acc := MProd Nat (Array Bands)
def insert (p : Net) (b : Slab) (i : Nat) (a : Acc) : Id (ForInStep Acc) :=
  let j := a.1
  let v := j+1
  let z := v+p.pair.toNat
  let w := z+(p.stack i != 0).toNat
  .yield ⟨w+(pairZ p i).toNat,a.2.push ⟨b[j]!,if p.pair then b[v]! else ground,
    if p.stack i != 0 then b[z]! else ground,if pairZ p i then b[w]! else ground⟩⟩

variable (p : Net) (k : Nat) (b : Slab)
theorem loop (n m : Nat) :
    forIn (List.range' (n+1) m) (MProd.mk (off p n) (collect p k b n)) (insert p b) =
      MProd.mk (off p (n+m)) (collect p k b (n+m)) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ,List.forIn_cons,show n+m.succ=n+1+m by omega]
    have h := ih (n+1)
    rw [level (by omega : 1 ≤ n+1)] at h
    exact h

def last (a : Acc) := a.2.push ({} : Bands)
theorem unpacked : unpackK p k b=(collect p k b p.n).push {} := by
  have h := congrArg last (loop p k b 0 p.n)
  rw [Nat.zero_add p.n] at h
  exact h

theorem len (n : Nat) : (collect p k b n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [collect,ih]
theorem lookup (l : i ≤ n) :
    (collect p k b n)[i]! = if i=0 then {x:=ramp p.m k} else stage p b i := by
  induction n with
  | zero => rw [show i=0 by omega]; rfl
  | succ n ih =>
    rw [collect]
    by_cases h : i ≤ n
    · rw [getOld _ (by rw [len];omega)]; exact ih h
    rw [getLast _ (by rw [len];omega),if_neg (by omega),show i=n+1 by omega]
theorem read (l : 1 ≤ i) (m : i ≤ p.n) : (unpackK p k b)[i]! = stage p b i := by
  rw [unpacked,getOld _ (by rw [len];omega),lookup p k b m,if_neg (by omega)]
theorem input : (unpackK p k b)[0]! = ({x:=ramp p.m k} : Bands) := by
  rw [unpacked,getOld _ (by rw [len];omega),lookup p k b (Nat.zero_le _),if_pos rfl]
theorem stop : (unpackK p k b)[p.n+1]! = ({} : Bands) := by
  rw [unpacked,getLast _ (by rw [len])]

theorem output (a : 1 ≤ p.n) : p.out=start p p.n := by
  rw [Net.out,initialEq,initEq,sizes,level a]
  unfold iw iz iy pairZ
  omega
#print axioms output
#print axioms read
#print axioms knot
end Delay.Path.Layout
