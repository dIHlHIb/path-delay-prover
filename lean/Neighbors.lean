import ProjectStack
namespace Delay.Path.Position
variable (q : Position)

theorem tight {l r y : Box} {s : Int} (g : s = -1 ∨ s = 1)
    (l0 : q.holds l q.prev) (r0 : q.holds r q.next) (hy : q.holds y q.y) :
    s*q.x ≤ q.U*(zip3 (y.side s) (l.side (-s)) (r.side (-s)) (fun t x z =>
      s*t+solve q.load (dot (-s*q.c) x + dot (-s*q.e) z))).eval q.a q.b := by
  have d := Int.mul_le_mul_of_nonneg_left (q.adj (s := -s) (by omega) l0 r0) (Int.le_of_lt q.scale)
  have e := congrArg (s*·) q.row
  dsimp only at e
  rw [Int.mul_add,Int.mul_left_comm s q.C,Int.mul_left_comm s q.C,Int.mul_left_comm s q.A] at e
  rw [Int.neg_mul,Int.mul_neg q.A] at d
  have m := q.divide (q.adjacent l r (-s)) (x := s*q.x-s*q.y) (by rw [Int.mul_sub]; omega)
  have t := q.signed g hy
  change _ ≤ q.U*(((y.side s).map (s*·)).zip
    ((q.adjacent l r (-s)).map (solve q.load)) (·+·)).eval q.a q.b
  rw [curveAdd,curveScale,Int.mul_add q.U]
  omega

theorem onX {r y f : Box} {s : Int} (g : s = -1 ∨ s = 1)
    (pc : 0 < q.c) (r0 : q.holds r q.next) (hy : q.holds y q.y) (hx : q.onFace f q.x s) :
    s*q.prev ≤ q.U*(zip3 (y.side s) (f.side s) (r.side (-s)) (fun t x z =>
      up ((times q.load (s*(t-x)) + dot (-s*q.e) z)*S) q.c)).eval q.a q.b := by
  let W := ((y.side s).zip (f.side s) (·-·)).map (s*·)
  let X := W.map (times q.load)
  let Y := (r.side (-s)).map (dot (-s*q.e))
  have yb : q.C*(s*q.y-s*q.x) ≤ q.A*(q.U*(S*X.eval q.a q.b)) := by
    apply q.multiply W
    have z := q.signed g hy
    unfold W
    unfold onFace at hx
    rw [curveScale,curveSub,Int.mul_sub s,Int.mul_sub q.U,
      Int.mul_left_comm q.U s ((f.side s).eval _ _),← hx]
    omega
  have nb : -s*(q.e*q.next) ≤ q.U*(S*Y.eval q.a q.b) := by
    have a := Int.mul_le_mul_of_nonneg_left (q.signed (s := -s) (by omega) r0) q.pe
    rw [Int.mul_left_comm q.e (-s),Int.mul_left_comm q.e q.U,← Int.mul_assoc q.e (-s),
      Int.mul_comm q.e (-s)] at a
    exact Int.le_trans a (Int.mul_le_mul_of_nonneg_left (curveDot q.pa q.pb _ _) (Int.le_of_lt q.pu))
  let Z := X.zip Y (·+·)
  have z : q.c*(s*q.prev) ≤ q.U*(S*Z.eval q.a q.b) := by
    apply Int.le_of_mul_le_mul_left _ q.scale
    have e := congrArg (s*·) q.row
    dsimp only at e
    rw [Int.mul_add s,Int.mul_left_comm s q.C,Int.mul_left_comm s q.C,Int.mul_left_comm s q.A,
      Int.mul_add s,Int.mul_left_comm s q.c,Int.mul_add q.A] at e
    rw [Int.mul_sub q.C] at yb
    have d := Int.mul_le_mul_of_nonneg_left nb (Int.le_of_lt q.scale)
    rw [Int.neg_mul,Int.mul_neg] at d
    unfold Z
    rw [curveAdd,Int.mul_add S,Int.mul_add q.U,Int.mul_add q.A]
    omega
  have w := curveDiv q.pa q.pb pc (Z.map (·*S))
  rw [show Z.map (·*S) = Z.map (S*·) by
    simp only [Curve.map]; congr 1 <;> exact Int.mul_comm _ _,curveScale] at w
  apply Int.le_of_mul_le_mul_left _ pc
  have a := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt q.pu)
  rw [Int.mul_left_comm q.U q.c] at a
  have m := Int.le_trans z a
  rw [show Z.map (S*·) = Z.map (·*S) by
    simp only [Curve.map]; congr 1 <;> exact Int.mul_comm _ _] at m
  exact m

#print axioms tight
#print axioms onX
end Delay.Path.Position
