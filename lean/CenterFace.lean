import Slack
namespace Delay.Spline

def offset (x : Box) (s : Int) :=
  (x.side s).zip (center x) (fun y z => s*y-s*z)

def err (m : Int) (e : Edge) (x : Box) (s : Int) :=
  gap (center x) (2*m*s) (gap (x.side s) (2*m*s) e)

def room (m : Int) (e : Edge) (x : Box) (s : Int) : Bool :=
  let d := offset x s
  0 ≤ d.a && 1 ≤ d.b && 1 ≤ d.c && (d.a != 0 || (err m e x s).1 ≤ 0)

def fits (m : Int) (e : Edge) (x : Box) : Bool :=
  room m e x (-1) && room m e x 1

def wide (x : Box) : Bool :=
  x.lo.a+2 ≤ x.hi.a && x.lo.b+2 ≤ x.hi.b && x.lo.c+2 ≤ x.hi.c

theorem spacious {x : Box} (h : wide x = true) (m : Int) (e : Edge) : fits m e x = true := by
  simp only [wide,Bool.and_eq_true,decide_eq_true_eq] at h
  simp [fits,room,offset,center,Curve.zip,Box.side,mid]
  omega

theorem difference (x : Box) (s a b : Int) :
    (offset x s).eval a b = s*(x.side s).eval a b - s*(center x).eval a b := by
  simp only [offset,Curve.zip,Curve.eval,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm]
  omega

def size (m : Int) (e : Edge) (x : Box) (s : Int) :=
  absI (err m e x s).1 + absI (err m e x s).2

theorem estimate {x : Box} {s m H a b : Int} {e : Edge}
    (sign : s = -1 ∨ s = 1) (h : fits m e x = true) (large : size m e x s ≤ H)
    (p : 0 < H) (ha : 0 < a) (hb : 0 ≤ b) (fine : 2*H ≤ a+b) :
    let y := s*(center x).eval a b
    let z := s*(center x).eval (a-1) (b+1)
    let f := x.side s
    let v := gap f (2*m*s) e
    (a+b)*(2*m*(z-y)) ≤ (a+b)*(slope a b v+(a+b))+2*H*(s*f.eval a b-y) := by
  have ht : room m e x s = true := by
    have u := (Bool.and_eq_true _ _).mp h
    rcases sign with rfl|rfl
    · exact u.1
    exact u.2
  simp only [room,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at ht
  unfold size absI at large
  have u := absorb (u := (err m e x s).1) (v := (err m e x s).2)
    ha hb ht.1.1.1 ht.1.1.2 ht.1.2 (by omega) (by omega) (by omega) p fine
  change (a+b)*slope a b (err m e x s) ≤ (a+b)*(a+b)+2*H*(offset x s).eval a b at u
  rw [difference] at u
  dsimp only
  rw [derivative _ _ _ _ _ (gap (x.side s) (2*m*s) e),Int.mul_add,Int.mul_add (a+b) _ (a+b)]
  unfold err at u
  omega

#print axioms spacious
#print axioms difference
#print axioms estimate
end Delay.Spline
