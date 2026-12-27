import Charges
namespace Delay.Path.Position
variable (q : Position)

theorem stack (h : q.paired) (s : Int) (f : Curve)
    (b : s*(q.w-q.y) ≤ q.U*f.eval q.a q.b) :
    s*q.z ≤ q.U*((flat (s*S)).zip ((f.map (times q.load)).map (4*·)) (·+·)).eval q.a q.b := by
  have e := q.multiply f b
  have t := congrArg (s*·) h
  dsimp only at t
  rw [Int.mul_left_comm s (4*q.C),Int.mul_left_comm s (q.A*S),Int.mul_sub s,
    Int.mul_assoc 4] at t
  have n := Int.mul_pos q.scale (show 0 < S by decide)
  have c : s*(q.w-q.y) = s*q.w-s*q.y := Int.mul_sub _ _ _
  rw [← c] at t
  rw [curveAdd,curveConst,curveScale,Int.mul_left_comm (sq _) s,Int.mul_add q.U,
    Int.mul_left_comm q.U s,Int.mul_left_comm q.U 4]
  apply Int.le_of_mul_le_mul_left _ n
  rw [Int.mul_add,Int.mul_left_comm _ 4]
  unfold rail at t
  rw [Int.mul_sub s q.z,Int.mul_sub (q.A*S)] at t
  have z : q.A*(q.U*(S*(f.map (times q.load)).eval q.a q.b)) =
      q.A*S*(q.U*(f.map (times q.load)).eval q.a q.b) := by ac_rfl
  rw [← z]
  omega

theorem fromY {w y : Box} {s : Int} (g : s = -1 ∨ s = 1) (h : q.paired)
    (hy : q.onFace y q.y s) (hw : q.holds w q.w) :
    s*q.z ≤ q.U*((w.side s).zip (y.side s)
      (fun r t => s*S+4*times q.load (s*(r-t)))).eval q.a q.b := by
  have e := q.signed g hw
  apply q.stack h s (((w.side s).zip (y.side s) (·-·)).map (s*·))
  unfold onFace at hy
  rw [curveScale,curveSub,Int.mul_sub s,Int.mul_sub s,Int.mul_sub q.U,
    Int.mul_left_comm q.U s ((y.side s).eval _ _),← hy]
  omega

theorem fromW {w y : Box} {s : Int} (g : s = -1 ∨ s = 1) (h : q.paired)
    (hw : q.onFace w q.w s) (hy : q.holds y q.y) :
    (-s)*q.z ≤ q.U*((y.side s).zip (w.side s)
      (fun r t => -s*S+4*times q.load (s*(r-t)))).eval q.a q.b := by
  have e := q.signed g hy
  have a := q.stack h (-s) (((y.side s).zip (w.side s) (·-·)).map (s*·))
  apply a
  unfold onFace at hw
  rw [curveScale,curveSub,Int.neg_mul,Int.mul_sub s,Int.mul_sub s,Int.mul_sub q.U,
    Int.mul_left_comm q.U s ((w.side s).eval _ _),← hw]
  omega

#print axioms stack
#print axioms fromY
#print axioms fromW
end Delay.Path.Position
