import Outward
namespace Delay.Path
variable {a b : Int}

theorem curveScale (x : Curve) (s : Int) :
    (x.map (s*·)).eval a b = s*x.eval a b := by
  simp only [Curve.eval,Curve.map,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem curveAdd (x y : Curve) :
    (x.zip y (·+·)).eval a b = x.eval a b + y.eval a b := by
  simp only [Curve.eval,Curve.zip,Int.mul_add]; omega

theorem curveSub (x y : Curve) :
    (x.zip y (·-·)).eval a b = x.eval a b - y.eval a b := by
  simp only [Curve.eval,Curve.zip,Int.mul_sub]; omega

theorem curveConst (v : Int) : (flat v).eval a b = sq (a+b)*v := by
  simp only [Curve.eval,flat,sq,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm b a]
  omega

theorem curveMap (u : 0 ≤ a) (v : 0 ≤ b) {A B : Int} {f : Int → Int}
    (h : ∀ x, A*x ≤ B*f x) (p : Curve) : A*p.eval a b ≤ B*(p.map f).eval a b := by
  have g (x t : Int) (e : 0 ≤ t) : A*(t*x) ≤ B*(t*f x) := by
    rw [Int.mul_left_comm,Int.mul_left_comm B]
    exact Int.mul_le_mul_of_nonneg_left (h x) e
  simp only [Curve.eval,Curve.map,Int.mul_add A,Int.mul_add B]
  exact Int.add_le_add (Int.add_le_add (g _ _ (Int.mul_nonneg u u))
    (g _ _ (Int.mul_nonneg (by omega) v))) (g _ _ (Int.mul_nonneg v v))

theorem curveSolve {D A : Int} {c : Edge} (u : 0 ≤ a) (v : 0 ≤ b)
    (n : 0 ≤ A) (p : 0 < c.1) (q : c.1 ≤ c.2) (h : Within c D A) (x : Curve) :
    A*S*x.eval a b ≤ D*(x.map (solve c)).eval a b :=
  curveMap u v (fun t => by rw [Int.mul_assoc]; exact solvePoint p q n h _) x

theorem curveTimes {D A : Int} {c : Edge} (u : 0 ≤ a) (v : 0 ≤ b)
    (n : 0 ≤ A) (h : Within c D A) (x : Curve) :
    D*x.eval a b ≤ A*S*(x.map (times c)).eval a b :=
  curveMap u v (timesPoint n h) x

theorem curveDot (u : 0 ≤ a) (v : 0 ≤ b) (c : Int) (x : Curve) :
    c*x.eval a b ≤ S*(x.map (dot c)).eval a b :=
  curveMap u v (fun t => by rw [Int.mul_comm S]; exact rounded (by decide)) x

theorem curveDiv {d : Int} (u : 0 ≤ a) (v : 0 ≤ b) (p : 0 < d) (x : Curve) :
    x.eval a b ≤ d*(x.map (fun z => up z d)).eval a b := by
  have z := curveMap (A := 1) (B := d) (f := fun z => up z d) u v
    (fun t => by rw [Int.one_mul,Int.mul_comm d]; exact rounded p) x
  rwa [Int.one_mul] at z

def Band (U a b : Int) (w : Box) (x : Int) :=
  U*w.lo.eval a b ≤ x ∧ x ≤ U*w.hi.eval a b

theorem relax (u : 0 ≤ a) (v : 0 ≤ b) (x y : Curve) (s : Int) :
    x.eval a b ≤ (x.zip y (fun r q => max r (s*q))).eval a b := by
  unfold Curve.eval Curve.zip
  dsimp only
  exact Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) (Int.mul_nonneg u u))
    (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) (Int.mul_nonneg (by omega) v)))
    (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) (Int.mul_nonneg v v))

theorem project {U s x : Int} {w : Box} {limit : Curve} (u : 0 ≤ a) (v : 0 ≤ b)
    (pu : 0 ≤ U) (sg : s = -1 ∨ s = 1) (given : Band U a b w x)
    (h : s*x ≤ U*limit.eval a b) (force : Bool) :
    Band U a b (narrow w s limit force) x := by
  have d := Int.le_trans h (Int.mul_le_mul_of_nonneg_left (relax u v limit (w.side (-s)) s) pu)
  unfold narrow
  dsimp only
  split
  · rcases sg with rfl|rfl <;>
      simp only [show ¬(-1:Int)>0 by decide,show (1:Int)>0 by decide,↓reduceIte,
        Band] at given ⊢ <;> rw [curveScale] <;>
      simp only [Int.neg_one_mul,Int.one_mul,Int.mul_neg] at d ⊢ <;> omega
  exact given

#print axioms curveSolve
#print axioms curveTimes
#print axioms curveDiv
#print axioms project
end Delay.Path
