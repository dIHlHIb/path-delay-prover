import Current
namespace Delay.Path

def voltage (u : Box) (l h a b : Int) :=
  l*u.lo.eval a b+h*u.hi.eval a b

-- V is one volt in the chosen units. The denominator of J in mA
-- is 100 V². The device weight already includes the requested sign.
def J (d : Device) (V g x y t : Int) :=
  d.weight*(hinge (d.pol*(g+y-V)-t)-hinge (d.pol*(g+x-V)-t))

theorem argValue (d : Device) (u : Box) (f : Curve) (l h t a b : Int) :
    (d.arg u l h t f).eval a b =
    d.pol*(voltage u l h a b+(l+h)*f.eval a b-(l+h)*S*sq (a+b))-t*sq (a+b) := by
  have gen (x y z : Int) :
      l*(d.pol*(x+z-S)-d.low)+h*(d.pol*(y+z-S)-d.low)-(t-(l+h)*d.low) =
      d.pol*(l*x+h*y+(l+h)*z-(l+h)*S)-t := by
    simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_left_comm l d.pol,
      Int.mul_left_comm h d.pol]
    omega
  simp only [Device.arg,mix,Curve.zip,argLine,Curve.eval,gen,voltage,sq]
  have eq : (a+b)*(a+b)=a*a+2*a*b+b*b := by
    rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm b a,Int.mul_assoc 2]
    omega
  rw [eq]
  simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def Enclosed (d : Device) (c a b x y : Int) :=
  d.weight*(d.pol*(c*d.p.eval a b)) ≤ d.weight*(d.pol*x) ∧
  d.weight*(d.pol*y) ≤ d.weight*(d.pol*(c*d.q.eval a b))

theorem signedBound (d : Device) (u : Box) (l h a b x y t : Int)
    (z : Enclosed d (l+h) a b x y) :
    J d ((l+h)*S*sq (a+b)) (voltage u l h a b) x y (t*sq (a+b)) ≤ d.actual u l h t a b := by
  have w := diffusion (d.pol*(voltage u l h a b-(l+h)*S*sq (a+b))-t*sq (a+b)) z.1 z.2
  have e (v : Int) : d.pol*(voltage u l h a b-(l+h)*S*sq (a+b))-t*sq (a+b)+d.pol*v =
      d.pol*(voltage u l h a b+v-(l+h)*S*sq (a+b))-t*sq (a+b) := by
    simp only [Int.mul_add,Int.mul_sub]; omega
  unfold Device.actual
  rw [argValue,argValue]
  simp only [weighted,e] at w
  exact w

theorem select {s pol k c x y : Int} (u v : Box) (th : Edge) (a b : Int)
    (sign : s = -1 ∨ s = 1) (p : pol = -1 ∨ pol = 1) (pk : 0 ≤ k)
    (l : c*u.lo.eval a b ≤ x) (g : x ≤ c*u.hi.eval a b)
    (r : c*v.lo.eval a b ≤ y) (h : y ≤ c*v.hi.eval a b) :
    Enclosed (device s pol k th u v) c a b x y := by
  have := Int.mul_le_mul_of_nonneg_left l pk
  have := Int.mul_le_mul_of_nonneg_left g pk
  have := Int.mul_le_mul_of_nonneg_left r pk
  have := Int.mul_le_mul_of_nonneg_left h pk
  rcases sign with rfl|rfl <;> rcases p with rfl|rfl <;>
    simp [Enclosed,device,Box.side,Int.neg_mul,Int.mul_neg] <;> omega

variable {u : Box} {d e : Device} {l h t s a b x y X Y : Int}

theorem transistor (ord : u.ordered = true) (legal : d.legal)
    (pl : 0 ≤ l) (ph : 0 ≤ h) (c : 0 < l+h) (pt : d.threshold (l+h) t)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) (z : Enclosed d (l+h) a b x y) :
    J d ((l+h)*S*sq (a+b)) (voltage u l h a b) x y (t*sq (a+b)) ≤
      scaleCurrent a b (l+h) (current u d) :=
  Int.le_trans (signedBound _ _ _ _ _ _ _ _ _ z) (oneCurrent ord legal pl ph c pt pa pb p)

theorem switches (ord : u.ordered = true) (pd : d.legal) (pe : e.legal)
    (pl : 0 ≤ l) (ph : 0 ≤ h) (c : 0 < l+h)
    (pt : d.threshold (l+h) t) (ps : e.threshold (l+h) s)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b)
    (z : Enclosed d (l+h) a b x y) (w : Enclosed e (l+h) a b X Y) :
    J d ((l+h)*S*sq (a+b)) (voltage u l h a b) x y (t*sq (a+b)) +
    J e ((l+h)*S*sq (a+b)) (voltage u l h a b) X Y (s*sq (a+b)) ≤
      scaleCurrent a b (l+h) (current u d (some e)) :=
  Int.le_trans (Int.add_le_add (signedBound _ _ _ _ _ _ _ _ _ z)
    (signedBound _ _ _ _ _ _ _ _ _ w)) (pairCurrent ord pd pe pl ph c pt ps pa pb p)

#print axioms argValue
#print axioms signedBound
#print axioms select
#print axioms transistor
#print axioms switches
end Delay.Path

namespace Delay.Path

-- If g/c is between x and y, rescale the common denominator by k.
-- This also covers a collapsed gate interval.
theorem freeze {c g x y : Int} (p : 0 < c) (l : c*x ≤ g) (h : g ≤ c*y) :
    ∃ a b k : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 < k ∧ a+b=k*c ∧ a*x+b*y=k*g := by
  have w := Int.le_of_mul_le_mul_left (Int.le_trans l h) p
  by_cases e : x = y
  · exact ⟨c,0,1,by omega,by omega,by decide,by omega,by rw [e] at l ⊢; omega⟩
  refine ⟨c*y-g,g-c*x,y-x,by omega,by omega,by omega,?_,?_⟩
  · rw [Int.mul_comm _ c,Int.mul_sub]
    omega
  rw [Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.mul_right_comm c y x,
    Int.mul_comm y g,Int.mul_comm x g]
  omega

theorem terminalExample :
    J testDrive (3*S*sq (2+3)) (voltage testGate 1 2 2 3) (3*half*25) (3*S*25) (3*350*milli*25) +
    J testRestore (3*S*sq (2+3)) (voltage testGate 1 2 2 3) (3*half*25) 0 (3*360*milli*25) ≤
      scaleCurrent 2 3 3 (current testGate testDrive (some testRestore)) :=
  switches (t := 3*350*milli) (s := 3*360*milli) (by decide) (by left; rfl) (by right; rfl)
    (by decide) (by decide) (by decide) (by unfold Device.threshold; decide)
    (by unfold Device.threshold; decide) (by decide) (by decide) (by decide)
    (by unfold Enclosed; decide) (by unfold Enclosed; decide)

#print axioms freeze
#print axioms terminalExample
end Delay.Path
