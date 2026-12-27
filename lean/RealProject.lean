import MarginList
import RealSolve
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {s : Int} {i : Nat} {r a : R} {v : Box}
theorem sideR (h : band r v a) (sg : Sign s) : Z s*a ≤ Z s*bez r (v.side s) := by
  rcases sg with e|e
  · subst s
    change Z (-1)*a ≤ Z (-1)*bez r v.lo
    rw [ZN,Z1]
    exact lin h.1 (by cring)
  subst s; change Z 1*a ≤ Z 1*bez r v.hi
  rw [Z1,one_mul,one_mul]; exact h.2

theorem weak (t : UnitI r) (f g : Curve) (s : Int) :
    bez r f ≤ bez r (f.zip g (fun a b => max a (s*b))) := by
  exact mixMono t (mixMono t (zle (Int.le_max_left _ _)) (zle (Int.le_max_left _ _)))
    (mixMono t (zle (Int.le_max_left _ _)) (zle (Int.le_max_left _ _)))

theorem narrowR (t : UnitI r) (sg : Sign s) (h : band r v a)
    {f : Curve} (l : Z s*a ≤ bez r f) (b : Bool) : band r (narrow v s f b) a := by
  have d := tr l (weak t f (v.side (-s)) s)
  unfold narrow
  dsimp only
  split
  · rcases sg with e|e
    · subst s
      simp only [show ¬(-1:Int)>0 by decide,↓reduceIte,band,In,scaleB,ZN,Z1] at d ⊢
      exact ⟨lin d (by cring),h.2⟩
    subst s
    simp only [show (1:Int)>0 by decide,↓reduceIte,band,In,scaleB,Z1,one_mul] at d ⊢
    exact ⟨h.1,d⟩
  exact h

def neighbors (p : Net) (u : State) (i : Nat) :=
  Z (p.link i)*x u (i-1)+Z (p.link (i+1))*x u (i+1)
def Y (q : Params p) (u : State) (i : Nat) :=
  x u i+inv (q.C i)*neighbors p u i
def quarter (x : R) := V*inv (Z 4)*x
def W (q : Params p) (u : State) (i : Nat) :=
  Y q u i+inv (q.C i)*quarter (z u i-V)

theorem rowY (q : Params p) (u : State) (ok : p.valid=true) (a : Stage p i) :
    q.C i * (Y q u i-x u i) = neighbors p u i := by
  unfold Y
  exact lc (invE (q.load ok a).good) (neighbors p u i) (by cring)

theorem rowW (q : Params p) (u : State) (ok : p.valid=true) (a : Stage p i) :
    q.C i * (W q u i-Y q u i) = quarter (z u i-V) := by
  unfold W
  exact lc (invE (q.load ok a).good) (quarter (z u i-V)) (by cring)

theorem four : 0 < Z 4 := zp (by decide)
theorem quarterEq (x : R) : Z 4*quarter x=V*x := by
  unfold quarter
  exact lc (invE four) (V*x) (by cring)

theorem splitBound {c : Int} (t : UnitI r) (pc : 0 ≤ Z c)
    (h : band r v a) (sg : Sign s) :
    Z s*(Z c*a) ≤ V*bez r ((v.side s).map (dot (s*c))) := by
  have z := ml pc (sideR h sg)
  have b := bezMap t (dotR (s*c)) (v.side s)
  rw [ZM] at b
  exact tr (lin z (by cring)) b

def adj (p : Net) (i : Nat) (l n : Box) (s : Int) :=
  (l.side s).zip (n.side s) (fun x z => dot (s*p.link i) x+dot (s*p.link (i+1)) z)

theorem sumB (t : UnitI r) (ok : p.valid=true) (sg : Sign s)
    {u : State} {l n : Box} (h : band r l (x u (i-1))) (g : band r n (x u (i+1))) :
    Z s*neighbors p u i ≤ V*bez r (adj p i l n s) := by
  have D := add_le_add (splitBound t (linkN ok i) h sg) (splitBound t (linkN ok (i+1)) g sg)
  change _ ≤ V*bez r (((l.side s).map (dot (s*p.link i))).zip ((n.side s).map (dot (s*p.link (i+1)))) (·+·))
  rw [addB,mul_add,neighbors,mul_add]
  exact D

theorem divB {C m : R} {b : Edge} (t : UnitI r) (c : Pivot b C)
    (f : Curve) (z : C*m ≤ V*bez r f) : m ≤ bez r (f.map (solve b)) :=
  cut c.good (tr z (bezMap t (solveR c.pos c.value) f))

theorem tightenR {b : Array Bands} {u : State} {q : Params p} (ok : p.valid=true)
    (t : UnitI r) (a : Stage p i) (h : band r b[i]!.x (x u i))
    (l : band r b[i-1]!.x (x u (i-1))) (n : band r b[i+1]!.x (x u (i+1)))
    (y : p.pair=true → band r b[i]!.y (Y q u i)) :
    band r (tighten p b i) (x u i) := by
  simp only [tighten]
  split
  · exact h
  rename_i f
  have P : p.pair=true := by cases e : p.pair <;> simp [e] at f ⊢
  have step (s : Int) (sg : Sign s) (v : Box) (m : band r v (x u i)) :
      band r (narrow v s (zip3 (b[i]!.y.side s) (b[i-1]!.x.side (-s))
        (b[i+1]!.x.side (-s)) (fun y l h =>
          s*y+solve (p.cap i) (dot (-s*p.link i) l+dot (-s*p.link (i+1)) h)))) (x u i) := by
    have z := sumB (i := i) t ok (s := -s) (by unfold Sign at *; omega) l n
    have w := divB (m := Z s*(x u i-Y q u i)) t (q.load ok a) _ (tr (eqle (by
      rw [ZN]; exact lc (rowY q u ok a) (-Z s) (by cring))) z)
    apply narrowR t sg m
    change _ ≤ bez r (((b[i]!.y.side s).map (s*·)).zip
      ((adj p i b[i-1]!.x b[i+1]!.x (-s)).map (solve (p.cap i))) (·+·))
    rw [addB,scaleB]
    exact lin2 (sideR (y P) sg) w (by cring)
  exact step 1 (.inr rfl) _ (step (-1) (.inl rfl) _ h)

#print axioms tightenR
#print axioms rowW
end Delay.Path.Circuit
