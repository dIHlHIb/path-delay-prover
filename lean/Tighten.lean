import StackOutput
namespace Delay.Path

theorem narrowOrder {x : Box} {s : Int} (g : s = -1 ∨ s = 1) (o : x.ordered = true)
    (f : Curve) (force : Bool) : (narrow x s f force).ordered = true := by
  unfold narrow
  dsimp only
  split
  · rcases g with rfl|rfl <;> simp [Box.ordered,Curve.map,Curve.zip,Box.side] <;> omega
  exact o

theorem tightenedOrder (p : Net) (b : Array Bands) (i : Nat) (o : b[i]!.x.ordered = true) :
    (tighten p b i).ordered = true := by
  simp only [tighten]
  split
  · exact o
  simp only [List.foldl_cons,List.foldl_nil]
  exact narrowOrder (Or.inr rfl) (narrowOrder (Or.inl rfl) o _ _) _ _

namespace Position
variable (q : Position)

theorem tightened {p : Net} {b : Array Bands} {i : Nat}
    (left : q.c = p.link i) (right : q.e = p.link (i+1)) (cap : q.load = p.cap i)
    (x : q.holds b[i]!.x q.x)
    (prev : q.holds b[i-1]!.x q.prev) (next : q.holds b[i+1]!.x q.next)
    (y : p.pair = true → q.holds b[i]!.y q.y) :
    q.holds (tighten p b i) q.x := by
  simp only [tighten]
  split
  · exact x
  rename_i h
  have paired : p.pair = true := by
    cases e : p.pair <;> simp [e] at h ⊢
  have a := q.tight (Or.inl rfl) prev next (y paired)
  have c := q.tight (Or.inr rfl) prev next (y paired)
  rw [cap,left,right] at a c
  exact project q.pa q.pb (Int.le_of_lt q.pu) (Or.inr rfl)
    (project q.pa q.pb (Int.le_of_lt q.pu) (Or.inl rfl) x a false) c false

variable {x y z w l r : Box} {s : Int}

theorem chargeBands (sg : s = -1 ∨ s = 1)
    (prev : q.holds l q.prev) (next : q.holds r q.next)
    (hx : q.holds x q.x) (hy : q.onFace y q.y s) :
    q.holds (narrow x (-s) ((q.adjacent l r s).zip (y.side s)
      (fun t u => solve q.load t-s*u)) true) q.x :=
  project q.pa q.pb (Int.le_of_lt q.pu) (by omega : -s = -1 ∨ -s = 1)
    hx (q.rowFace sg prev next hy) true

theorem drivingBands (sg : s = -1 ∨ s = 1) (eq : q.paired)
    (prev : q.holds l q.prev) (next : q.holds r q.next)
    (hx : q.holds x q.x) (hy : q.holds y q.y) (hz : q.holds z q.z)
    (hw : q.onFace w q.w s) :
    q.holds (narrow x (-s) (zip3 (q.adjacent l r s) (z.side s) (w.side s)
      (fun t j k => solve q.load (t+up (s*(j-S)) 4)-s*k))) q.x ∧
    q.holds (narrow z (-s) ((y.side s).zip (w.side s)
      (fun t u => -s*S+4*times q.load (s*(t-u))))) q.z := by
  have sign : -s = -1 ∨ -s = 1 := by omega
  exact ⟨project q.pa q.pb (Int.le_of_lt q.pu) sign hx
    (q.combinedFace sg eq prev next hz hw) false,
    project q.pa q.pb (Int.le_of_lt q.pu) sign hz (q.fromW sg eq hw hy) false⟩

theorem internalBand (sg : s = -1 ∨ s = 1) (eq : q.paired)
    (hy : q.onFace y q.y s) (hz : q.holds z q.z) (hw : q.holds w q.w) :
    q.holds (narrow z s ((w.side s).zip (y.side s)
      (fun t u => s*S+4*times q.load (s*(t-u))))) q.z :=
  project q.pa q.pb (Int.le_of_lt q.pu) sg hz (q.fromY sg eq hy hw) false

theorem previousBand (sg : s = -1 ∨ s = 1)
    (pc : 0 < q.c) (prev : q.holds l q.prev) (next : q.holds r q.next)
    (hy : q.holds y q.y) (hx : q.onFace x q.x s) :
    let f := zip3 (y.side s) (x.side s) (r.side (-s)) (fun t a b =>
      up ((times q.load (s*(t-a)) + dot (-s*q.e) b)*S) q.c)
    let g := f.zip (l.side (-s)) (fun a z => max (s*z) a)
    q.holds (if g.high < 145*(S/100) then narrow l s g else l) q.prev := by
  dsimp only
  split
  · apply project q.pa q.pb (Int.le_of_lt q.pu) sg prev
    simp only [Int.max_comm (s*_)]
    exact Int.le_trans (q.onX sg pc next hy hx) (Int.mul_le_mul_of_nonneg_left
      (relax q.pa q.pb _ _ s) (Int.le_of_lt q.pu))
  exact prev

#print axioms tightened
#print axioms chargeBands
#print axioms drivingBands
#print axioms internalBand
#print axioms previousBand
end Position
#print axioms narrowOrder
#print axioms tightenedOrder
end Delay.Path
