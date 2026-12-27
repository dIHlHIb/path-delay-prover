import GridMatrix
import InspectArrays
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

def range (e : Edge) (x : R) := In (Z e.1) (Z e.2) x
def thresh (th : Edge) : Edge := ((350+th.1)*milli,(350+th.2)*milli)
def count (p : Net) (i : Nat) := if p.stack i == 0 then 2 else 4
abbrev Stage (p : Net) (i : Nat) := 1 ≤ i ∧ i ≤ p.n
-- Voltages and capacitances are in S units per V and per fF.
-- A single parameter vector is used on both sides of every knot.
structure Params (p : Net) where
  duration : R
  C : Nat → R
  th : Nat → Nat → R
  rise : range p.duration duration
  loads : ∀ i, Stage p i → range (p.cap i) (C i)
  thresholds : ∀ i, Stage p i → ∀ j, j < count p i →
    range (thresh (p.g i).th[j]!) (th i j)

variable {p : Net}
theorem linkN (ok : p.valid = true) (i : Nat) : 0 ≤ Z (p.link i) := by
  apply znn
  by_cases a : 1 ≤ i
  · exact RowSystem.links ok i a
  rw [show i=0 by omega]
  simp [Net.link]

def matrix (ok : p.valid = true) (q : Params p) : Flow.Chain where
  n := p.n
  C := q.C
  c := fun i => Z (p.link i)
  links := linkN ok
  last := by rw [lastLink,Z0]
  dom := by
    intro i a b
    rw [← ZA]
    exact lt_of_lt_of_le (zlt (loads ok i a b).2.2.2) (q.loads i ⟨a,b⟩).1
#print axioms matrix

def V := Z S
def H (u : R) := pos u * pos u
def J (pol k : Int) (g x z th : R) :=
  Z (pol*k) * (H (Z pol*(g+z-V)-th) - H (Z pol*(g+x-V)-th))

structure Local where
  g : R
  x : R
  z : R
  th : Nat → R

namespace Local
variable (a : Local) (t k : Int)
def upCurrent := J 1 k a.g a.x (if t==1 then a.z else V) (a.th 0)
def downCurrent := J (-1) (98-k) a.g a.x (if t == -1 then a.z else 0) (a.th 1)
def on (t : Int) := if t == 1 then V else (0:R)
def partner := J t (if t==1 then k else 98-k) (on t) a.z (on t) (a.th 2)
def parallel := J (-t) (if t==1 then 98-k else k) (on t) a.x
  (if t==1 then 0 else V) (a.th 3)
def total := (if t == 0 then 0 else a.parallel t k) + (a.upCurrent t k+a.downCurrent t k)
def internal := a.partner t k - (if t == 1 then a.upCurrent t k else a.downCurrent t k)
def current (which : Nat) :=
  if which=2 then a.internal t k else
  if which=3 then a.total t k + a.internal t k else a.total t k
end Local

abbrev State := Vec Nat
def x (u : State) (i : Nat) := u (2*i)
def z (u : State) (i : Nat) := u (2*i+1)
def site (q : Params p) (u : State) (i : Nat) : Local :=
  ⟨x u (i-1),x u i,z u i,q.th i⟩
def Params.rate (q : Params p) (k : Nat) : R :=
  if rising p k then q.duration*Z (S/10000) else V

-- Divide by 100*S to convert the integer-strength law to S units of mA.
-- The rate is in S clock units, the links and loads in S units of fF.
def Params.source (q : Params p) (k : Nat) (u : State) (i : Nat) (which : Nat := 0) :=
  q.rate k * (site q u i).current (p.stack i) (strength i) which * inv (Z (100*S))
def Params.node (q : Params p) (k : Nat) (u : State) (i : Nat) :=
  if p.stack i == 0 then 0 else Z 4*q.source k u i 2 * inv V

def velocity (ok : p.valid = true) (q : Params p) (k : Nat) (u : State) (i : Nat) :=
  (matrix ok q).solve (fun j => q.source k u j) (Z (inputSlope p k)) i

def field (ok : p.valid = true) (q : Params p) (k : Nat) (u : State) (j : Nat) :=
  if j/2 ≤ p.n then
    (if j%2=0 then velocity ok q k u (j/2)
    else if j/2=0 then 0 else q.node k u (j/2)) * inv (Z p.m)
  else 0

def limited (A : R) (u : State) : State := fun j => clip A (u j)
def auxiliary (ok : p.valid = true) (q : Params p) (k : Nat) (A : R) : Flow.Field Nat :=
  fun u => field ok q k (limited A u)

variable {A : R} (ok : p.valid = true) (q : Params p) (k : Nat)
theorem law (u : State) {i : Nat} (a : Stage p i) :
    Z (p.link i)*velocity ok q k u (i-1) + q.C i*velocity ok q k u i +
    Z (p.link (i+1))*velocity ok q k u (i+1) = q.source k u i :=
  (matrix ok q).row _ _ i a.1 a.2

theorem jGood {g f h : State → R} (a : Good g) (b : Good f) (c : Good h)
    (s w : Int) (t : R) : Good (fun u => J s w (g u) (f u) (h u) t) := by
  have piece (q : State → R) (v : Good q) :
      Good (fun u => H (Z s*(g u+q u-V)-t)) := by
    have w := (((constant (Z s)).mul ((a.add v).sub (constant V))).sub (constant t)).positive
    exact w.mul w
  exact (constant _).mul ((piece _ c).sub (piece _ b))

theorem sourceGood (pA : 0 ≤ A) (i j : Nat) :
    Good (fun u => q.source k (limited A u) i j) := by
  have xg (l : Nat) : Good (fun u => x (limited A u) l) := clipped pA _
  have zg (l : Nat) : Good (fun u => z (limited A u) l) := clipped pA _
  have ig (l : Int) (v : R) : Good (fun u => if p.stack i == l then z (limited A u) i else v) := by
    cases h : p.stack i == l <;> simp only [h,Bool.false_eq_true,↓reduceIte]
    · exact constant _
    exact zg _
  have d : Good (fun u => (site q (limited A u) i).upCurrent (p.stack i) (strength i)) :=
    jGood (xg _) (xg _) (ig _ _) _ _ _
  have e : Good (fun u => (site q (limited A u) i).downCurrent (p.stack i) (strength i)) :=
    jGood (xg _) (xg _) (ig _ _) _ _ _
  have g : Good (fun u => (site q (limited A u) i).parallel (p.stack i) (strength i)) :=
    jGood (constant _) (xg _) (constant _) _ _ _
  have v : Good (fun u => (site q (limited A u) i).partner (p.stack i) (strength i)) :=
    jGood (constant _) (zg _) (constant _) _ _ _
  have T : Good (fun u => (site q (limited A u) i).total (p.stack i) (strength i)) := by
    unfold Local.total
    apply Good.add _ (d.add e)
    cases h : p.stack i == 0 <;> simp only [h,Bool.false_eq_true,↓reduceIte]
    · exact g
    exact constant _
  have N : Good (fun u => (site q (limited A u) i).internal (p.stack i) (strength i)) := by
    unfold Local.internal
    apply v.sub
    cases h : p.stack i == 1 <;> simp only [h,Bool.false_eq_true,↓reduceIte]
    · exact e
    exact d
  unfold Params.source Local.current
  apply Good.mul _ (constant _)
  apply Good.mul (constant _)
  by_cases a : j=2
  · simp only [a,↓reduceIte]; exact N
  by_cases b : j=3
  · simp only [a,b,↓reduceIte,show ¬(3:Nat)=2 by decide]; exact T.add N
  simp only [a,b,↓reduceIte]; exact T

theorem bounded (pA : 0 ≤ A) : ∃ B K, Regular (auxiliary ok q k A) B K := by
  apply regular (n := 2*p.n+2)
  · intro j h
    simp only [auxiliary,field,if_pos (show j/2 ≤ p.n by omega)]
    apply Good.mul _ (constant _)
    by_cases w : j%2=0
    · simp only [w,↓reduceIte]
      exact (matrix ok q).solveGood (fun i => sourceGood q k pA i 0) (constant _) _
    simp only [w,↓reduceIte,Params.node]
    by_cases v : j/2=0
    · simp only [v,↓reduceIte]; exact constant _
    simp only [v,↓reduceIte]
    cases e : p.stack (j/2) == 0 <;> simp only [e,Bool.false_eq_true,↓reduceIte]
    · exact ((constant _).mul (sourceGood q k pA _ 2)).mul (constant _)
    exact constant _
  intro j h u
  simp only [auxiliary,field,if_neg (show ¬ j/2 ≤ p.n by omega)]

theorem continuation (pA : 0 ≤ A) (X : State) :
    ∃ u : Flow.Path Nat, u 0=X ∧ Approx (auxiliary ok q k A) 0 1 u 0 := by
  obtain ⟨_,_,g⟩ := bounded ok q k pA
  exact existsIntegral g zero_le_one X

#print axioms law
#print axioms bounded
#print axioms continuation
end Delay.Path.Circuit
