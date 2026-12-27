import Messages
namespace Delay.Path.Message

-- A fixed boundary has no diagonal correction. An interior neighbor
-- requires the checked reduction, with no interval needed at zero link.
inductive Correction (A c : Int) (m : Message) (before after : Edge) : Prop where
  | known (w : m.w = 0) (same : before = after)
      (pos : 0 < before.1) (ord : before.1 ≤ before.2)
  | pivot (p : Edge) (range : c ≠ 0 → Within p m.d (A*m.w)) (ok : reduce before c p = some after)

variable {a b : Message} {A Z l r s c C e H x y z : Int} {d i j : Edge}

theorem adjust {D w : Int}
    (pa : 0 < A) (pw : 0 ≤ w) (pv : 0 < a.d) (pq : 0 ≤ a.w)
    (cap : Within d D (A*w)) (ok : Correction A c a d i) :
    0 < i.1 ∧ i.1 ≤ i.2 ∧ Within i (D*a.d-c*A*(c*A)*a.w*w) (A*(w*a.d)) := by
  cases ok with
  | known h same p q =>
    have l := Int.mul_le_mul_of_nonneg_right cap.1 (Int.le_of_lt pv)
    have u := Int.mul_le_mul_of_nonneg_right cap.2 (Int.le_of_lt pv)
    rw [← same,h,Int.mul_zero,Int.zero_mul,Int.sub_zero]
    simp only [Int.mul_assoc] at l u
    exact ⟨p,q,l,u⟩
  | pivot _ b g => exact reduceBound pa pw pv pq cap b g

theorem firstCorrection (pa : 0 < A) (pv : 0 < a.d) (pq : 0 ≤ a.w)
    (cap : Within d C A) (ok : Correction A c a d i) :
    (a.eliminate (c*A) C H).controls A i := by
  have z := adjust (w := 1) pa (by decide) pv pq
    (D := C) (by rw [Int.mul_one]; exact cap) ok
  simp only [Int.mul_one,Int.one_mul] at z
  exact z

theorem centerCorrection (pa : 0 < A) (pv : 0 < a.d) (pq : 0 ≤ a.w)
    (rv : 0 < b.d) (rq : 0 ≤ b.w)
    (cap : Within d C A) (left : Correction A c a d i) (right : Correction A e b i j) :
    (center a b (c*A) C (e*A) H).controls A j :=
  adjust (w := a.d) pa (Int.le_of_lt pv) rv rq
    (firstCorrection (H := H) pa pv pq cap left).2.2 right

theorem adjacent {u v : Edge}
    (pa : 0 < A) (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r) (pc : 0 ≤ c)
    (route : Route a (c*A) x y)
    (load : Within d C A) (left : Correction A c a d i)
    (drive : s*H ≤ A*S*Z*linear l r u) (prior : a.cap Z l r (-s) v) :
    (a.eliminate (c*A) C H).cap Z l r s (mapE (solve i) (plus u v c)) := by
  obtain ⟨p,q,_⟩ := along route
  have h := pivot q p
  exact bound pa pz pl pr (Int.le_of_lt h) (firstCorrection pa h q.1 load left)
    (oneSide pa pz pl pr pc h drive prior)

theorem voltageBound {u v w : Edge}
    (pa : 0 < A) (pz : 0 < Z) (pl : 0 ≤ l) (pr : 0 ≤ r)
    (pc : 0 ≤ c) (pe : 0 ≤ e)
    (prev : Route a (c*A) x y) (next : Route b (e*A) z y)
    (dom : c*A+e*A < C) (law : c*A*x+C*y+e*A*z=H)
    (load : Within d C A) (left : Correction A c a d i) (right : Correction A e b i j)
    (drive : s*H ≤ A*S*Z*linear l r u)
    (before : a.cap Z l r (-s) v) (after : b.cap Z l r (-s) w) :
    s*y ≤ Z*linear l r (mapE (solve j) (plus (plus u v c) w e)) := by
  obtain ⟨p,q,_⟩ := along prev
  obtain ⟨m,n,_⟩ := along next
  have g := pivot q p
  have h := pivot n m
  obtain ⟨wf,pf,eq⟩ := twoSided prev next dom law
  have t := bound pa pz pl pr (Int.le_of_lt wf)
    (centerCorrection pa g q.1 h n.1 load left right)
    (bothSides pa pz pl pr pc pe g h drive before after)
  unfold cap at t
  rw [← eq,Int.mul_left_comm s,Int.mul_assoc _ Z] at t
  exact Int.le_of_mul_le_mul_left t pf

#print axioms adjacent
#print axioms centerCorrection
#print axioms voltageBound
end Delay.Path.Message
