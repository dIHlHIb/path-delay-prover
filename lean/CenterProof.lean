import CenterLocal
import WaveEnd
namespace Delay.Spline

def firstFits (m : Int) (r : Margins) (bs : List Slab) : Bool :=
  match bs with
  | [] => false
  | b::_ =>
    match r 0 b with
    | none => false
    | some es => es.all fun e => b.all (fits m e)

theorem openings {m : Int} {r : Margins} {bs : List Slab}
    (first : firstFits m r bs = true) (rest : bs.tail.all (fun b => b.all wide) = true) :
    ∀ k b es, bs[k]? = some b → r k b = some es → ∀ e ∈ es, b.all (fits m e) = true := by
  intro k b es atRow z e mem
  cases bs with
  | nil => contradiction
  | cons d ds =>
    cases k with
    | zero =>
      simp at atRow
      subst d
      simp only [firstFits,z] at first
      exact List.all_eq_true.mp first e mem
    | succ k =>
      have hh : ds[k]? = some b := by simpa using atRow
      have t := List.all_eq_true.mp rest b (List.mem_of_getElem? hh)
      apply Array.all_eq_true.mpr
      intro i hi
      exact spacious (Array.all_eq_true.mp t i hi) _ _

end Delay.Spline
namespace Delay.Path.Decoded
open Spline

-- Consistency of all analytic inputs for this table. These curves
-- interpolate the bands. No device equation is used in this construction.
def HasExample (p : Net) (rows : List Slab) :=
  ∃ v : Wave, Nonempty (v.Speed p.out) ∧
    Majorants p.m (localMargins (slab p) rows) (v.readings.trace 0 0) ∧
    AtKnot (v.readings.trace 0 0) 0 p.initial

theorem interpolate {p : Net} {a b : Int} {bs : List Slab}
    (ok : accepts (slab p) (window p a b) p.initial bs = true) (pm : 0 < p.m)
    (start : average p.initialK[outputK p]! = 0)
    (first : firstFits p.m (slabK p) bs = true)
    (rest : bs.tail.all (fun d => d.all wide) = true) : HasExample p bs := by
  rw [← slabEq] at first
  refine ⟨(through ok).wave,?_,major pm ok (openings first rest),initial ok⟩
  apply hasSpeed _ _ bs.length
  · change (choose bs p.initial 0 p.out).a = 0
    rw [beginMean ((Bool.and_eq_true _ _).mp ok).2,Net.out,initialEq]
    exact start
  intro k h
  exact done bs p.initial k p.out h

#print axioms interpolate
end Delay.Path.Decoded
