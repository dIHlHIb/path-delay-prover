import Term
namespace Delay.Path

def Device.arg (d : Device) (u : Box) (l h t : Int) (f : Curve) :=
  mix (argLine d u.lo f) (argLine d u.hi f) l h (t-(l+h)*d.low)

def Device.actual (d : Device) (u : Box) (l h t a b : Int) :=
  d.weight*(hinge ((d.arg u l h t d.q).eval a b)-hinge ((d.arg u l h t d.p).eval a b))

def gate (u : Box) (l h : Int) (r : Bool) := l*endOf u.lo r+h*endOf u.hi r

theorem argEnd (d : Device) (u : Box) (l h t : Int) (f : Curve) (r : Bool) :
    endOf (d.arg u l h t f) r =
      d.pol*(gate u l h r-(l+h)*S)-t+(l+h)*(d.pol*endOf f r) := by
  cases r <;> simp [endOf,Device.arg,gate,mix,argLine,Curve.zip,Int.mul_add,Int.add_mul,Int.mul_sub,
    Int.mul_left_comm l d.pol,Int.mul_left_comm h d.pol] <;> omega

def output (d : Device) (u : Box) (l h t : Int) (r : Bool) :=
  d.live r (l+h) (gate u l h r) t

theorem outputEq (d : Device) (u : Box) (l h t : Int) (r : Bool) :
    output d u l h t r =
      d.weight*(hinge (endOf (d.arg u l h t d.q) r)-hinge (endOf (d.arg u l h t d.p) r)) := by
  rw [argEnd,argEnd]; rfl

def part (d : Device) (u : Box) (j : Int) (f : Curve) :=
  term (j*d.weight) (argLine d u.lo f) (argLine d u.hi f)

theorem padEq (d : Device) (u : Box) :
    d.pad u = absI d.weight*(part d u (-1) d.p + part d u 1 d.q) := rfl

variable {l h a b t : Int} {d : Device}

theorem partCost (u : Box) (f : Curve) (j : Int)
    (pl : 0 ≤ l) (ph : 0 ≤ h) (c : 0 < l+h) (pt : d.threshold (l+h) t)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) :
    let v := d.arg u l h t f
    j*d.weight*(4*(hinge (v.eval a b)-blend a b v)) ≤
      absI (j*d.weight)*(sq (sq (a+b))*((l+h)*(l+h)*part d u j f)) := by
  have s := mixedShape pl ph (Int.sub_nonneg_of_le pt.1) (argLine d u.lo f) (argLine d u.hi f)
  have r := signedCost pa pb p s (j*d.weight)
  rw [scalePenalty c] at r
  exact r

def linearValue (a b : Int) (x y : Int) :=
  (a+b)*(sq (a+b)*(a*x+b*y))

theorem blendDiff (d : Device) (u : Box) (l h t a b : Int) :
    d.weight * (blend a b (d.arg u l h t d.q)-blend a b (d.arg u l h t d.p)) =
    linearValue a b (output d u l h t false) (output d u l h t true) := by
  rw [outputEq,outputEq]
  simp only [endOf,Bool.false_eq_true,↓reduceIte,blend,linearValue,Int.mul_add,Int.add_mul,
    Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem deviceBound (u : Box)
    (pl : 0 ≤ l) (ph : 0 ≤ h) (c : 0 < l+h) (pt : d.threshold (l+h) t)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) :
    4*d.actual u l h t a b ≤
    4*linearValue a b (output d u l h t false) (output d u l h t true) +
      sq (sq (a+b))*((l+h)*(l+h)*d.pad u) := by
  have q := partCost u d.q 1 pl ph c pt pa pb p
  have r := partCost u d.p (-1) pl ph c pt pa pb p
  rw [← blendDiff,padEq]
  have eq (x y : Int) :
      sq (sq (a+b))*((l+h)*(l+h)*(absI d.weight*(x+y))) =
      absI d.weight*(sq (sq (a+b))*((l+h)*(l+h)*x))+
      absI d.weight*(sq (sq (a+b))*((l+h)*(l+h)*y)) := by
    rw [Int.mul_add (absI d.weight),Int.mul_add ((l+h)*(l+h)),Int.mul_add (sq _)]
    congr 1 <;> ac_rfl
  rw [eq]
  dsimp only at q r
  simp only [Int.one_mul,Int.neg_one_mul,show absI (-d.weight)=absI d.weight by unfold absI; omega,
    Int.neg_mul,Int.mul_left_comm d.weight 4,Int.mul_sub,Device.actual] at q r ⊢
  omega

#print axioms argEnd
#print axioms padEq
#print axioms deviceBound
end Delay.Path
