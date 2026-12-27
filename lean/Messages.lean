import Outward
namespace Delay.Path.Message

def controls (a : Message) (A : Int) (d : Edge) :=
  0 < d.1 ∧ d.1 ≤ d.2 ∧ Within d a.d (A*a.w)

def rate (a : Message) (A Z l r s : Int) (v : Edge) :=
  s*a.h ≤ A*a.w*S*Z*linear l r v

def cap (a : Message) (Z l r s : Int) (v : Edge) :=
  s*a.h ≤ a.d*Z*linear l r v

variable {a b : Message} {A Z l r s c C H : Int} {x y d : Edge}

theorem bound (pa : 0 < A) (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (w : 0 ≤ a.w) (e : a.controls A d) (z : a.rate A Z l r s x) :
    a.cap Z l r s (mapE (solve d) x) := by
  have v := Int.mul_le_mul_of_nonneg_left
    (solveLine e.1 e.2.1 (Int.mul_nonneg (Int.le_of_lt pa) w) e.2.2 pl pr x) (Int.le_of_lt pz)
  rw [← Int.mul_assoc,Int.mul_comm Z _,← Int.mul_assoc Z,Int.mul_comm Z a.d] at v
  exact Int.le_trans z v

theorem incorporate {w h : Int} (pa : 0 < A) (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (pc : 0 ≤ c) (pw : 0 ≤ w) (pd : 0 < b.d)
    (z : s*h ≤ A*w*S*Z*linear l r x) (u : b.cap Z l r (-s) y) :
    s*(h*b.d-c*A*b.h*w) ≤ A*(w*b.d)*S*Z*linear l r (plus x y c) := by
  have d := Int.mul_le_mul_of_nonneg_right z (Int.le_of_lt pd)
  have e := Int.mul_le_mul_of_nonneg_left (show -s*b.h ≤ b.d*Z*linear l r y from u)
    (Int.mul_nonneg (Int.mul_nonneg pc (Int.le_of_lt pa)) pw)
  have g := Int.mul_le_mul_of_nonneg_left (plusLine pl pr x y c)
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt pa) pw) (Int.le_of_lt pd))
      (Int.le_of_lt pz))
  rw [Int.mul_add] at g
  have t := Int.add_le_add d e
  rw [show s*h*b.d+c*A*w*(-s*b.h)=s*(h*b.d-c*A*b.h*w) by
    rw [Int.neg_mul,Int.mul_neg,← Int.sub_eq_add_neg,Int.mul_sub]; congr 1 <;> ac_rfl] at t
  apply Int.le_trans t
  rw [show A*(w*b.d)*S*Z*linear l r (plus x y c) =
    A*w*b.d*Z*(S*linear l r (plus x y c)) by ac_rfl]
  apply Int.le_trans _ g
  have e1 : A*w*S*Z*linear l r x*b.d=A*w*b.d*Z*(S*linear l r x) := by ac_rfl
  have e2 : c*A*w*(b.d*Z*linear l r y)=A*w*b.d*Z*(c*linear l r y) := by ac_rfl
  rw [e1,e2]
  exact Int.le_refl _

theorem oneSide (pa : 0 < A) (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (pc : 0 ≤ c) (pd : 0 < b.d)
    (z : s*H ≤ A*S*Z*linear l r x) (u : b.cap Z l r (-s) y) :
    (b.eliminate (c*A) C H).rate A Z l r s (plus x y c) := by
  have j := incorporate (w := 1) pa pz pl pr pc (by decide) pd
    (x := x) (h := H) (by rw [Int.mul_one]; exact z) u
  simp only [Int.mul_one,Int.one_mul] at j
  exact j

theorem bothSides {e : Int} {z : Edge}
    (pa : 0 < A) (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (pc : 0 ≤ c) (pe : 0 ≤ e) (pd : 0 < a.d) (pf : 0 < b.d)
    (g : s*H ≤ A*S*Z*linear l r x) (u : a.cap Z l r (-s) y) (v : b.cap Z l r (-s) z) :
    (center a b (c*A) C (e*A) H).rate A Z l r s (plus (plus x y c) z e) :=
  incorporate (w := a.d) pa pz pl pr pe (Int.le_of_lt pd) pf
    (oneSide (C := C) pa pz pl pr pc pd g u) v

#print axioms bound
#print axioms incorporate
#print axioms bothSides
end Delay.Path.Message
