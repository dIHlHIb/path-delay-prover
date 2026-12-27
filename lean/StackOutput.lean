import Neighbors
namespace Delay.Path.Position

theorem combinedFace (q : Position) {l r z w : Box} {s : Int} (g : s = -1 ∨ s = 1)
    (pair : q.paired) (l0 : q.holds l q.prev) (r0 : q.holds r q.next)
    (hz : q.holds z q.z) (hw : q.onFace w q.w s) :
    (-s)*q.x ≤ q.U*(zip3 (q.adjacent l r s) (z.side s) (w.side s) (fun t j k =>
      solve q.load (t+up (s*(j-S)) 4) - s*k)).eval q.a q.b := by
  let T := (q.adjacent l r s)
  let V := ((z.side s).zip (flat S) (·-·)).map (s*·)
  let R := V.map (fun v => up v 4)
  let F := T.zip R (·+·)
  have init : s*(q.z-q.rail) ≤ q.U*V.eval q.a q.b := by
    have a := q.signed g hz
    unfold V rail
    rw [curveScale,curveSub,curveConst,Int.mul_sub s,Int.mul_sub s,
      Int.mul_sub q.U,Int.mul_left_comm q.U s (sq _*S)]
    omega
  have z1 := Int.le_trans init (Int.mul_le_mul_of_nonneg_left
    (curveDiv q.pa q.pb (by decide : (0:Int) < 4) V) (Int.le_of_lt q.pu))
  have b : q.C*(s*q.w-s*q.y) ≤ q.A*(q.U*(S*R.eval q.a q.b)) := by
    have a := Int.mul_le_mul_of_nonneg_left z1 (Int.le_of_lt (Int.mul_pos q.scale (by decide : 0 < S)))
    have t := congrArg (s*·) pair
    dsimp only at t
    rw [Int.mul_left_comm s (4*q.C),Int.mul_left_comm s (q.A*S),Int.mul_sub s q.w,
      Int.mul_assoc 4] at t
    rw [← t] at a
    apply Int.le_of_mul_le_mul_left _ (by decide : (0:Int)<4)
    apply Int.le_trans a
    change q.A*S*(q.U*(4*R.eval q.a q.b)) ≤ _
    rw [show q.A*S*(q.U*(4*R.eval q.a q.b)) = 4*(q.A*(q.U*(S*R.eval q.a q.b))) by ac_rfl]
    exact Int.le_refl _
  have j : s*q.w-s*q.x ≤ q.U*(F.map (solve q.load)).eval q.a q.b := by
    apply q.divide F
    have a := Int.mul_le_mul_of_nonneg_left (q.adj g l0 r0) (Int.le_of_lt q.scale)
    have m := congrArg (s*·) q.row
    dsimp only at m
    rw [Int.mul_add s,Int.mul_left_comm s q.C,Int.mul_left_comm s q.C,Int.mul_left_comm s q.A] at m
    rw [Int.mul_sub] at b
    unfold F T
    rw [curveAdd,Int.mul_sub,Int.mul_add S,Int.mul_add q.U,Int.mul_add q.A]
    omega
  change _ ≤ q.U*((F.map (solve q.load)).zip ((w.side s).map (s*·)) (·-·)).eval q.a q.b
  unfold onFace at hw
  rw [curveSub,curveScale,Int.mul_sub q.U,Int.mul_left_comm q.U s,← hw,Int.neg_mul]
  omega

def exampleRow : Position :=
  ⟨1,S,1,1,0,80000000000,80000000000,(975000000000,1025000000000),
    half,half,half,580000000000,600000000000,480000000000,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold Within; decide,by decide⟩

theorem rowExample :
    exampleRow.paired ∧
    (-1)*exampleRow.x ≤ exampleRow.U*(zip3
      (exampleRow.adjacent (fixed (flat half)) (fixed (flat half)) 1)
      ((fixed (flat 600000000000)).side 1) ((fixed (flat 480000000000)).side 1)
      (fun t j k => solve exampleRow.load (t+up (1*(j-S)) 4)-1*k)).eval exampleRow.a exampleRow.b := by
  have h : exampleRow.paired := by unfold paired; decide
  exact ⟨h,exampleRow.combinedFace (Or.inr rfl) h
    (by unfold holds Band; decide) (by unfold holds Band; decide) (by unfold holds Band; decide)
    (by unfold onFace; decide)⟩

#print axioms combinedFace
#print axioms rowExample
end Delay.Path.Position
