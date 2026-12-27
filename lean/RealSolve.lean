import RealBounds
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {i k : Nat} {d : Pivots} {r : R}
structure Pivot (b : Edge) (D : R) : Prop where
  pos : 0 < b.1
  value : range b D
theorem Pivot.good {b : Edge} {D : R} (h : Pivot b D) : 0 < D :=
  lt_of_lt_of_le (zp h.pos) h.value.1

theorem Params.load (q : Params p) (ok : p.valid=true) (a : Stage p i) :
    Pivot (p.cap i) (q.C i) := ⟨(Delay.Path.loads ok i a.1 a.2).2.1,q.loads i a⟩

def cross (p : Net) (i : Nat) (x : R) := Z (p.link i)*Z (p.link i)*x
def leftD (q : Params p) : Nat → R
  | 0 => 1
  | i+1 => if i=0 then q.C (i+1) else q.C (i+1)-cross p (i+1) (inv (leftD q i))
def L (q : Params p) (i : Nat) := if i=0 then 0 else inv (leftD q i)
def Rgt (ok : p.valid=true) (q : Params p) (i : Nat) := inv ((matrix ok q).pivot (p.n+1-i))
def diag (ok : p.valid=true) (q : Params p) (i : Nat) :=
  leftD q i-cross p (i+1) (Rgt ok q (i+1))

theorem leftEq (q : Params p) (a : 1 ≤ i) :
    leftD q i=q.C i-cross p i (L q (i-1)) := by
  cases i with
  | zero => omega
  | succ i =>
    simp only [leftD,L,Nat.add_sub_cancel]
    split
    · unfold cross; cring
    rfl

theorem leftPivot (q : Params p) (pv : pivots p=some d) (a : Stage p i) :
    Pivot d.left[i]! (leftD q i) := by
  obtain ⟨ok,sz,h,_⟩ := Pass.equations pv
  induction i with
  | zero => have := a.1; omega
  | succ i ih =>
    have e := h (i+1) a.1 (by rw [sz]; exact Nat.succ_lt_succ a.2)
    rw [leftD]
    by_cases z : i=0
    · rw [if_pos z]
      rw [if_pos (by simp [z])] at e
      rw [← Option.some.inj e]
      exact q.load ok a
    rw [if_neg z]
    rw [if_neg (by simp [z]),Nat.add_sub_cancel] at e
    have w := ih ⟨by omega,Nat.le_of_succ_le a.2⟩
    exact ⟨(reduceR (q.loads _ a) (fun _ => ⟨w.value,w.good⟩) e).1,
      (reduceR (q.loads _ a) (fun _ => ⟨w.value,w.good⟩) e).2⟩

variable (ok : p.valid=true) (q : Params p)

theorem rightPivot (pv : pivots p=some d) {j : Nat} (le : j<p.n) :
    Pivot d.right[p.n-j]! ((matrix ok q).pivot (j+1)) ∧
    Pivot d.diag[p.n-j]! (diag ok q (p.n-j)) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have a : Stage p (p.n-j) := ⟨by omega,by omega⟩
    obtain ⟨g,f⟩ := (Pass.equations pv).2.2.2.2.2 (p.n-j) a.1 a.2
    have t (z : p.link (p.n-j+1) ≠ 0) :
        range d.right[p.n-j+1]! ((matrix ok q).pivot j) ∧ 0 < (matrix ok q).pivot j := by
      cases j with
      | zero => rw [Nat.sub_zero,lastLink] at z; contradiction
      | succ j =>
        have m := (ih j (by omega) (by omega)).1
        rw [show p.n-(j+1)+1=p.n-j by omega]
        exact ⟨m.value,m.good⟩
    have r := reduceR (q.loads _ a) t g
    have l := reduceR (leftPivot q pv a).value t f
    rw [Flow.Chain.pivot,diag,Rgt,show p.n+1-(p.n-j+1)=j by omega]
    exact ⟨⟨r.1,r.2⟩,⟨l.1,l.2⟩⟩

theorem piv (pv : pivots p=some d) (a : Stage p i) :
    Pivot d.right[i]! ((matrix ok q).pivot (p.n+1-i)) ∧ Pivot d.diag[i]! (diag ok q i) := by
  obtain ⟨l,h⟩ := a
  have g := rightPivot ok q pv (j := p.n-i) (by omega)
  rwa [show p.n-(p.n-i)=i by omega,show p.n-i+1=p.n+1-i by omega] at g

def preVal (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (i : Nat) :=
  velocity ok q k u i + Z (p.link (i+1))*velocity ok q k u (i+1)*L q i
def postVal (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (i : Nat) :=
  velocity ok q k u i + Z (p.link i)*velocity ok q k u (i-1)*Rgt ok q i

variable (k : Nat) (u : State)

theorem preEq (pv : pivots p=some d) (a : Stage p i) :
    leftD q i*preVal ok q k u i =
      q.source k u i - Z (p.link i)*preVal ok q k u (i-1) := by
  have e := invE (leftPivot q pv a).good
  have w := law ok q k u a
  have t := leftEq q a.1
  unfold preVal
  rw [show i-1+1=i by have := a.1; omega,show L q i=inv (leftD q i) by
    rw [L,if_neg (by have := a.1; omega)]]
  unfold cross at t
  refine lc e (Z (p.link (i+1))*velocity ok q k u (i+1)) ?_
  refine lc t (velocity ok q k u i) ?_
  exact lc w 1 (by cring)

theorem postEq (pv : pivots p=some d) (a : Stage p i) :
    (matrix ok q).pivot (p.n+1-i)*postVal ok q k u i =
      q.source k u i - Z (p.link (i+1))*postVal ok q k u (i+1) := by
  have e := invE (piv ok q pv a).1.good
  have w := law ok q k u a
  have t : (matrix ok q).pivot (p.n+1-i)=q.C i-cross p (i+1) (Rgt ok q (i+1)) := by
    obtain ⟨l,h⟩ := a
    rw [show p.n+1-i=p.n-i+1 by omega,Flow.Chain.pivot,Rgt,Nat.add_sub_add_right]
    change q.C (p.n-(p.n-i))-cross p (p.n-(p.n-i)+1) _=_
    rw [show p.n-(p.n-i)=i by omega]
  unfold postVal
  rw [Nat.add_sub_cancel]
  unfold cross at t
  rw [show Rgt ok q i=inv ((matrix ok q).pivot (p.n+1-i)) by rfl]
  refine lc e (Z (p.link i)*velocity ok q k u (i-1)) ?_
  refine lc t (velocity ok q k u i) ?_
  exact lc w 1 (by cring)

theorem diagEq (a : Stage p i) :
    diag ok q i*velocity ok q k u i =
      q.source k u i-Z (p.link i)*preVal ok q k u (i-1)-
        Z (p.link (i+1))*postVal ok q k u (i+1) := by
  rw [diag,leftEq q a.1,preVal,postVal,Nat.add_sub_cancel,show i-1+1=i by have := a.1; omega]
  unfold cross
  exact lc (law ok q k u a) 1 (by cring)

#print axioms piv
#print axioms preEq
#print axioms postEq
#print axioms diagEq
end Delay.Path.Circuit
