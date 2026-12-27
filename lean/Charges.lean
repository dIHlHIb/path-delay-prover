import Projection
namespace Delay.Path

structure Position where
  A : Int
  C : Int
  U : Int
  a : Int
  b : Int
  c : Int
  e : Int
  load : Edge
  prev : Int
  next : Int
  x : Int
  y : Int
  z : Int
  w : Int
  pa : 0 ≤ a
  pb : 0 ≤ b
  pu : 0 < U
  scale : 0 < A
  pc : 0 ≤ c
  pe : 0 ≤ e
  low : 0 < load.1
  ord : load.1 ≤ load.2
  range : Within load C A
  row : C*y = C*x + A*(c*prev+e*next)

namespace Position
variable (q : Position)

def rail := q.U*(sq (q.a+q.b)*S)
def paired := 4*q.C*(q.w-q.y)=q.A*S*(q.z-q.rail)
def holds (b : Box) (t : Int) := Band q.U q.a q.b b t
def onFace (b : Box) (t s : Int) := t=q.U*(b.side s).eval q.a q.b

theorem cp : 0 < q.C := Int.lt_of_lt_of_le (Int.mul_pos q.low q.scale) q.range.1

theorem signed {b : Box} {t s : Int} (g : s = -1 ∨ s = 1) (h : q.holds b t) :
    s*t ≤ q.U*(s*(b.side s).eval q.a q.b) := by
  unfold holds Band at h
  rcases g with rfl|rfl <;> simp [Box.side,Int.mul_neg] <;> omega

def adjacent (l r : Box) (s : Int) :=
  (l.side s).zip (r.side s) (fun x z => dot (s*q.c) x + dot (s*q.e) z)

theorem adj {l r : Box} {s : Int} (g : s = -1 ∨ s = 1)
    (l0 : q.holds l q.prev) (r0 : q.holds r q.next) :
    s*(q.c*q.prev+q.e*q.next) ≤ q.U*(S*(q.adjacent l r s).eval q.a q.b) := by
  have aux {v c : Int} {w : Box} (p : 0 ≤ c) (h : q.holds w v) :
      s*(c*v) ≤ q.U*(S*((w.side s).map (dot (s*c))).eval q.a q.b) := by
    have a := Int.mul_le_mul_of_nonneg_left (q.signed g h) p
    rw [Int.mul_left_comm c s,Int.mul_left_comm c q.U,← Int.mul_assoc c s,Int.mul_comm c s] at a
    exact Int.le_trans a (Int.mul_le_mul_of_nonneg_left (curveDot q.pa q.pb _ _) (Int.le_of_lt q.pu))
  change _ ≤ q.U*(S*((l.side s |>.map (dot (s*q.c))).zip
    ((r.side s).map (dot (s*q.e))) (·+·)).eval q.a q.b)
  rw [curveAdd,Int.mul_add S,Int.mul_add q.U,Int.mul_add s]
  exact Int.add_le_add (aux q.pc l0) (aux q.pe r0)

theorem divide (f : Curve) {x : Int} (h : q.C*x ≤ q.A*(q.U*(S*f.eval q.a q.b))) :
    x ≤ q.U*(f.map (solve q.load)).eval q.a q.b := by
  have k := Int.mul_le_mul_of_nonneg_left
    (curveSolve q.pa q.pb (Int.le_of_lt q.scale) q.low q.ord q.range f) (Int.le_of_lt q.pu)
  rw [Int.mul_assoc q.A S,Int.mul_left_comm q.U q.A,Int.mul_left_comm q.U q.C] at k
  exact Int.le_of_mul_le_mul_left (Int.le_trans h k) q.cp

theorem multiply (f : Curve) {x : Int} (h : x ≤ q.U*f.eval q.a q.b) :
    q.C*x ≤ q.A*(q.U*(S*(f.map (times q.load)).eval q.a q.b)) := by
  have k := Int.mul_le_mul_of_nonneg_left
    (curveTimes q.pa q.pb (Int.le_of_lt q.scale) q.range f) (Int.le_of_lt q.pu)
  rw [Int.mul_left_comm q.U q.C,Int.mul_assoc q.A S,Int.mul_left_comm q.U q.A] at k
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt q.cp)) k

theorem rowFace {l r y : Box} {s : Int} (g : s = -1 ∨ s = 1)
    (l0 : q.holds l q.prev) (r0 : q.holds r q.next) (hy : q.onFace y q.y s) :
    (-s)*q.x ≤ q.U*(((q.adjacent l r s).map (solve q.load)).zip
      (y.side s) (fun t z => t - s*z)).eval q.a q.b := by
  have d := Int.mul_le_mul_of_nonneg_left (q.adj g l0 r0) (Int.le_of_lt q.scale)
  have e := congrArg (s*·) q.row
  dsimp only at e
  rw [Int.mul_add,Int.mul_left_comm s q.C,Int.mul_left_comm s q.C,
    Int.mul_left_comm s q.A] at e
  have m := q.divide (q.adjacent l r s) (x := s*q.y-s*q.x) (by rw [Int.mul_sub]; omega)
  change _ ≤ q.U*(((q.adjacent l r s).map (solve q.load)).zip
    ((y.side s).map (s*·)) (·-·)).eval q.a q.b
  unfold onFace at hy
  rw [curveSub,curveScale,Int.mul_sub,Int.mul_left_comm q.U s,← hy,Int.neg_mul]
  omega

#print axioms adj
#print axioms divide
#print axioms multiply
#print axioms rowFace
end Position

-- Substitute both differential equations. F includes J exactly once.
theorem cancellation {C A c e x y z w l r rho F K J : Int}
    (row : C*y=C*x+A*(c*l+e*r)) (first : C*x+A*(c*l+e*r)=rho*F)
    (series : A*S*z=4*(rho*(K-J))) (sum : 4*C*(w-y)=A*S*z)
    : C*y=rho*F ∧ C*w=rho*(F-J+K) := by
  rw [Int.mul_sub,Int.mul_assoc 4 C,Int.mul_assoc 4 C] at sum
  simp only [Int.mul_sub,Int.mul_add] at series ⊢
  omega
#print axioms cancellation
end Delay.Path
