import ReplayK
namespace Delay.Path.Layout
inductive Kind | X | Y | N | W deriving Inhabited
structure Pin where
  i : Nat
  kind : Kind
  deriving Inhabited

variable (p : Net)
def pairZ (i : Nat) := p.pair && p.stack i == 1
def size (i : Nat) := 1+p.pair.toNat+(p.stack i != 0).toNat+(pairZ p i).toNat
def off : Nat → Nat
  | 0 => 0
  | n+1 => off n + size p (n+1)

def start (i : Nat) := off p (i-1)
def iy (i : Nat) := start p i+1
def iz (i : Nat) := iy p i+p.pair.toNat
def iw (i : Nat) := iz p i+(p.stack i != 0).toNat
def enabled (i : Nat) : Kind → Prop
  | .X => True
  | .Y => p.pair=true
  | .N => p.stack i≠0
  | .W => p.pair=true ∧ p.stack i=1
def index (i : Nat) : Kind → Nat
  | .X => start p i
  | .Y => iy p i
  | .N => iz p i
  | .W => iw p i
def initZ (i : Nat) : Int := if p.stack i == 1 then S else 0
def initial (i : Nat) : Kind → Int
  | .N => initZ p i
  | _ => 0
def pin : Nat → Nat → Pin
  | 0,_ => default
  | i+1,j =>
    if j<off p i then pin i j else
    ⟨i+1,if j=start p (i+1) then .X else if p.pair && j=iy p (i+1) then .Y else
      if j=iz p (i+1) then .N else .W⟩

variable {p} {i n j : Nat} {c : Kind}
theorem level (l : 1 ≤ i) : off p i=iw p i+(pairZ p i).toNat := by
  cases i with
  | zero => omega
  | succ i => simp [iw,iz,iy,start,off,size,Nat.add_assoc]

theorem limits (l : 1 ≤ i) (h : enabled p i c) :
    off p (i-1) ≤ index p i c ∧ index p i c < off p i := by
  rw [level l]
  cases c <;> simp only [index,enabled,iw,iz,iy,start,pairZ] at *
  · omega
  · simp [h]; omega
  · rw [show (p.stack i != 0) = true by exact bne_iff_ne.mpr h]; simp; omega
  · simp [h.1,h.2]; omega

theorem old (h : j<off p n) : pin p (n+1) j=pin p n j := by rw [pin,if_pos h]
theorem loc (l : 1 ≤ i) (u : i ≤ n) (h : enabled p i c) :
    index p i c < off p n ∧ pin p n (index p i c)=⟨i,c⟩ := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : i ≤ n
    · obtain ⟨b,e⟩ := ih a
      rw [old b,off]
      exact ⟨by omega,e⟩
    have e : i=n+1 := by omega
    subst i
    obtain ⟨g,k⟩ := limits l h
    refine ⟨k,?_⟩
    rw [Nat.add_sub_cancel] at g
    rw [pin,if_neg (Nat.not_lt_of_ge g)]
    cases c <;> simp only [index,enabled,iw,iz,iy,start,pairZ] at *
    · simp
    · simp [h]
    · by_cases t : p.pair=true <;> simp [t] <;> omega
    · simp [h.1,h.2]; rw [if_neg (by omega),if_neg (by omega)]

theorem covers (h : j < off p n) : ∃ i c, 1 ≤ i ∧ i ≤ n ∧ enabled p i c ∧ index p i c=j := by
  induction n with
  | zero => rw [off] at h; omega
  | succ n ih =>
    by_cases t : j<off p n
    · obtain ⟨i,c,a,b,d,e⟩ := ih t
      exact ⟨i,c,a,by omega,d,e⟩
    refine ⟨n+1,?_⟩
    rw [level (by omega)] at h
    by_cases a : j=start p (n+1)
    · exact ⟨.X,by omega,by omega,trivial,a.symm⟩
    have g : iy p (n+1) ≤ j := by simp [iy,start] at *; omega
    by_cases b : j<iz p (n+1)
    · simp only [iz] at b
      cases e : p.pair <;> simp [e] at b
      · omega
      exact ⟨.Y,by omega,by omega,e,show iy p (n+1)=j by omega⟩
    by_cases k : j<iw p (n+1)
    · unfold iw at k
      by_cases z : p.stack (n+1)=0
      · simp [z] at k; omega
      rw [show (p.stack (n+1) != 0) = true by exact bne_iff_ne.mpr z,Bool.toNat_true] at k
      exact ⟨.N,by omega,by omega,z,show iz p (n+1)=j by omega⟩
    cases e : pairZ p (n+1) <;> simp [e] at h
    · omega
    simp [pairZ] at e
    exact ⟨.W,by omega,by omega,e,show iw p (n+1)=j by omega⟩

def push (p : Net) (i : Nat) (v : Ends) :=
  let v := v.push (0,0)
  let v := if p.pair then v.push (0,0) else v
  let v := if p.stack i != 0 then v.push (initZ p i,initZ p i) else v
  if pairZ p i then v.push (0,0) else v
def action (p : Net) (i : Nat) (v : Ends) : Id (ForInStep Ends) := Id.run do
  let mut vs := v
  vs := vs.push (0,0)
  if p.pair then vs := vs.push (0,0)
  if p.stack i != 0 then
    let a := if p.stack i == 1 then S else 0
    vs := vs.push (a,a)
    if p.pair && p.stack i == 1 then vs := vs.push (0,0)
  return .yield vs

theorem pushEq (p : Net) (i : Nat) (v : Ends) : action p i v = .yield (push p i v) := by
  by_cases e : p.stack i=0 <;> cases a : p.pair <;>
    simp [action,push,pairZ,initZ,e,a] <;> try rfl
  split <;> rfl

def initialAt (p : Net) : Nat → Ends
  | 0 => #[]
  | i+1 => push p (i+1) (initialAt p i)

theorem initLoop (p : Net) (n l : Nat) :
    forIn (List.range' (n+1) l) (initialAt p n) (action p) = initialAt p (n+l) := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    rw [List.range'_succ,List.forIn_cons,pushEq,show n+l.succ=n+1+l by omega]
    exact ih (n+1)

theorem initEq (p : Net) : p.initialK=initialAt p p.n := by
  have h := initLoop p 0 p.n
  rw [Nat.zero_add p.n] at h
  exact h

theorem sizes (p : Net) (n : Nat) : (initialAt p n).size=off p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : p.pair <;> cases w : p.stack (n+1) != 0 <;> cases z : pairZ p (n+1) <;>
      simp only [initialAt,push,h,w,z,Bool.false_eq_true,↓reduceIte,Array.size_push,
        ih,off,size,Bool.toNat_true,Bool.toNat_false] <;> omega

#print axioms covers
#print axioms loc
#print axioms initEq
#print axioms sizes
end Delay.Path.Layout
