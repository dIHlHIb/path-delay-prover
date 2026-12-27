import Projection
import Terminals
namespace Delay.Path

-- A rational point of a slab. One volt is (l+h) S (a+b)^2.
structure Bias where
  a : Int
  b : Int
  l : Int
  h : Int
  pa : 0 ≤ a
  pb : 0 ≤ b
  total : 0 < a+b
  pl : 0 ≤ l
  ph : 0 ≤ h
  weight : 0 < l+h

namespace Bias
variable (q : Bias)

def V := (q.l+q.h)*S*sq (q.a+q.b)
def gate (u : Box) := voltage u q.l q.h q.a q.b
def within (v : Box) (x : Int) :=
  (q.l+q.h)*v.lo.eval q.a q.b ≤ x ∧ x ≤ (q.l+q.h)*v.hi.eval q.a q.b
def threshold (th : Edge) (t : Int) :=
  (q.l+q.h)*((350+th.1)*milli) ≤ t ∧ t ≤ (q.l+q.h)*((350+th.2)*milli)

def injection (pol k g x y t : Int) :=
  pol*k*(hinge (pol*(g+y-q.V)-t*sq (q.a+q.b)) - hinge (pol*(g+x-q.V)-t*sq (q.a+q.b)))

def bound (e : Edge) := scaleCurrent q.a q.b (q.l+q.h) e

theorem power : q.within supply q.V ∧ q.gate supply = q.V := by
  simp only [within,supply,fixed,gate,voltage,curveConst,V,Int.add_mul,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm,Int.le_refl,true_and]

theorem earth : q.within ground 0 ∧ q.gate ground = 0 := by
  simp [within,ground,fixed,gate,voltage,curveConst]

theorem signed (s pol k x y t : Int) (th : Edge) (u v z : Box) :
    s*q.injection pol k (q.gate u) x y t =
      J (device s pol k th v z) q.V (q.gate u) x y (t*sq (q.a+q.b)) := by
  simp only [injection,J,device,Int.mul_assoc]

variable {s pol k x y t : Int} {th : Edge} {u v z : Box}

theorem branch (ord : u.ordered = true) (sign : s = -1 ∨ s = 1)
    (leg : pol = -1 ∨ pol = 1) (pk : 0 ≤ k) (ht : q.threshold th t)
    (hx : q.within v x) (hy : q.within z y) :
    s*q.injection pol k (q.gate u) x y t ≤ q.bound (current u (device s pol k th v z)) := by
  rw [q.signed s pol k x y t th u v z]
  exact transistor ord leg.symm q.pl q.ph q.weight ht q.pa q.pb q.total
    (select v z th q.a q.b sign leg pk hx.1 hx.2 hy.1 hy.2)

theorem pair {k' y' t' : Int} {th' : Edge} {z' : Box}
    (ord : u.ordered = true) (sign : s = -1 ∨ s = 1) (pk : 0 ≤ k) (pk' : 0 ≤ k')
    (ht : q.threshold th t) (ht' : q.threshold th' t')
    (hx : q.within v x) (hy : q.within z y) (hy' : q.within z' y') :
    s*(q.injection 1 k (q.gate u) x y t + q.injection (-1) k' (q.gate u) x y' t') ≤
      q.bound (current u (device s 1 k th v z) (some (device s (-1) k' th' v z'))) := by
  rw [Int.mul_add,q.signed s 1 k x y t th u v z,q.signed s (-1) k' x y' t' th' u v z']
  exact switches ord (Or.inl rfl) (Or.inr rfl) q.pl q.ph q.weight ht ht' q.pa q.pb q.total
    (select v z th q.a q.b sign (Or.inr rfl) pk hx.1 hx.2 hy.1 hy.2)
    (select v z' th' q.a q.b sign (Or.inl rfl) pk' hx.1 hx.2 hy'.1 hy'.2)

theorem add (e f : Edge) : q.bound (plus e f) = q.bound e + q.bound f := by
  have h (r : Int) : dot S r = r := by
    unfold dot up
    rw [Int.mul_comm,← Int.neg_mul,Int.mul_ediv_cancel _ (by decide),Int.neg_neg]
  simp only [bound,scaleCurrent,linearValue,plus,h,Int.mul_add]
  omega

#print axioms branch
#print axioms pair
#print axioms add
end Bias
end Delay.Path
