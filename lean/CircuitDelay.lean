import Unique
import RealClock
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {u : Track}
    {rows : List Slab} {a b : Int}

def Outcome (q : Params p) (N : Nat) (u : Track) (a b L H : Int) :=
  ∃ (s : (wave q u).Speed p.out) (f : First (signal s)) (l h : Int) (t : R),
    FirstTouch _ f ∧ f.Round l h ∧ a≤l ∧ h≤b ∧ RealBounds p f L H ∧
    FirstAt p u N t ∧ In (Z l) (Z h) t ∧
    In (ps p (Z L)) (ps p (Z H)) (delayPS q t)

theorem signedBounds (v : Equation ok q rows.length u) :
    Majorants p.m (localMargins (slab p) rows) (trace q u) := by
  obtain ⟨_,j⟩ := trialOfSolution v.solution
  exact j.major

theorem circuitDelay (pass : accepts (slab p) (window p a b) p.initial rows=true)
    (v : Equation ok q rows.length u) :
    Outcome q rows.length u a b (Path.lower p a) (upper p b) := by
  obtain ⟨_,j⟩ := trialOfSolution v.solution
  obtain ⟨s,g⟩ := j.outputSpeed
  obtain ⟨f,l,h,t,c,z,w,rb⟩ := localDelay ok pass (wave q u).coherent (signedBounds v)
    (knotRead v.toJoinedRun q) (s.reads _ (by decide))
  have last : b≤rows.length*parts := endTick pass
  have bp : 0<b := of_decide_eq_true (((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp pass).1).1 |> (Bool.and_eq_true _ _).mp).2
  obtain ⟨r,hit,m⟩ := firstAt ok v.toJoinedRun f g c (Int.le_trans w last)
    (by unfold parts at last; omega)
  exact ⟨s,f,l,h,r,t,c,z,w,rb,hit,m,clockInterval ok q ⟨tr (zle z) m.1,tr m.2 (zle w)⟩⟩

def Guarantee (ok : p.valid=true) (q : Params p) (N : Nat) (a b L H : Int) :=
  (∃ u, Equation ok q N u) ∧ ∀ u, Equation ok q N u → Outcome q N u a b L H

theorem fromTable (ok : p.valid=true)
    (pass : accepts (slab p) (window p a b) p.initial rows=true) (q : Params p) :
    Guarantee ok q rows.length a b (Path.lower p a) (upper p b) := by
  obtain ⟨u,v⟩ := existsSolution ok q pass
  exact ⟨⟨u,v.equationForm⟩,fun _ => circuitDelay pass⟩

theorem fromFile {data : String} (pass : check p a b data=true) :
    ∃ (ok : p.valid=true) (bs : List Slab), readRows p.initial data false=some bs ∧
      ∀ q : Params p, Guarantee ok q bs.length a b (Path.lower p a) (upper p b) := by
  obtain ⟨v,z⟩ := (Bool.and_eq_true _ _).mp pass
  unfold validate at z
  split at z
  · contradiction
  rename_i bs e
  exact ⟨v,bs,e,fromTable v z⟩

-- One concrete vector per valid net, including degenerate boxes.
def lowVector (ok : p.valid=true) : Params p where
  duration := Z p.duration.1
  C i := Z (p.cap i).1
  th i j := Z (thresh (p.g i).th[j]!).1
  rise := by
    simp only [Net.valid,inRange,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨refl _,zle (by omega)⟩
  loads i a := ⟨refl _,zle (loads ok i a.1 a.2).2.2.1⟩
  thresholds := by
    intro i a j m
    obtain ⟨l,t⟩ := a
    simp only [Net.valid,Bool.and_eq_true] at ok
    have g := List.all_eq_true.mp ok.2 (i-1) (List.mem_range.mpr (by omega))
    simp only [show i-1+1=i by omega,Bool.and_eq_true,beq_iff_eq] at g
    have b : j<(p.g i).th.size := by
      rw [g.1.2]
      unfold count Net.stack at m
      by_cases z : ((p.g i).kind == .inv)=true
      · simp [z] at m ⊢; exact m
      rw [if_neg z]
      split at m <;> omega
    have r := Array.all_eq_true.mp g.2 j b
    simp only [inRange,Bool.and_eq_true,decide_eq_true_eq] at r
    refine ⟨refl _,zle ?_⟩
    rw [getElem!_pos (p.g i).th j b]
    exact Int.mul_le_mul_of_nonneg_right (Int.add_le_add_left r.1.2 350) (by decide)

#print axioms signedBounds
#print axioms circuitDelay
#print axioms fromTable
#print axioms fromFile
#print axioms lowVector
end Delay.Path.Circuit
