import Extrema
namespace Delay.Path

theorem rounded {a b : Int} (p : 0 < b) : a ≤ up a b*b := by
  have h := Int.emod_add_ediv (-a) b
  have := Int.emod_nonneg (-a) (Int.ne_of_gt p)
  unfold up
  rw [Int.neg_mul,Int.mul_comm _ b]
  omega

theorem tileIndex (d x : Int) (lo : 0 ≤ x) (N : Nat) (hi : x ≤ d*(N+1)) :
    ∃ j : Nat, j ≤ N ∧ d*j ≤ x ∧ x ≤ d*(j+1) := by
  induction N with
  | zero => exact ⟨0,Nat.le_refl _,by omega,hi⟩
  | succ n ih =>
    by_cases a : x ≤ d*(n+1)
    · obtain ⟨j,w,z⟩ := ih a
      exact ⟨j,by omega,z⟩
    exact ⟨n+1,Nat.le_refl _,by rw [Int.ofNat_succ]; omega,hi⟩

def leftTile (l h j : Int) := l+(h-l)*j/16
def rightTile (l h j : Int) := l+up ((h-l)*(j+1)) 16

theorem covers {l h c g : Int} (p : 0 < c) (a : c*l ≤ g) (b : g ≤ c*h) :
    ∃ j : Nat, j ≤ 15 ∧ c*leftTile l h j ≤ g ∧ g ≤ c*rightTile l h j := by
  have e : 16*(g-c*l) ≤ c*(h-l)*((15:Nat)+1:Int) := by
    rw [Int.mul_sub c]
    omega
  obtain ⟨j,z,u,v⟩ := tileIndex _ _ (by omega) 15 e
  rw [Int.mul_assoc c] at u v
  have s := Int.mul_le_mul_of_nonneg_left
    (show (h-l)*j/16*16 ≤ (h-l)*j by omega) (Int.le_of_lt p)
  have t := Int.mul_le_mul_of_nonneg_left (rounded (a := (h-l)*(j+1)) (by decide : (0:Int)<16))
    (Int.le_of_lt p)
  rw [← Int.mul_assoc c _ 16] at s t
  refine ⟨j,z,?_,?_⟩ <;> simp only [leftTile,rightTile,Int.mul_add c] <;> omega

def tiled (f : Int → Int) (n : Nat) :=
  (List.range n).foldl (fun m (j : Nat) => max m (f (j+1))) (f 0)

theorem bestTile (f : Int → Int) {j n : Nat} (z : j ≤ n) : f j ≤ tiled f n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero z]; exact Int.le_refl _
  | succ n ih =>
    unfold tiled at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases a : j = n+1
    · rw [a,Int.ofNat_succ]; exact Int.le_max_right _ _
    exact Int.le_trans (ih (by omega)) (Int.le_max_left _ _)

def pairBest (d e : Device) (r : Bool) (l h : Int) :=
  let joint := fun x y => d.value r x y + e.value r x y
  if d.weight*d.diff r*(e.weight*e.diff r)<0 then
    tiled (fun j => joint (leftTile l h j) (rightTile l h j)) 15
  else joint l h

def Device.threshold (d : Device) (c t : Int) := c*d.low ≤ t ∧ t ≤ c*d.high

theorem combined {d e : Device} {c g l h a b : Int} (r : Bool)
    (pd : d.legal) (pe : e.legal) (p : 0 < c) (gl : c*l ≤ g) (gh : g ≤ c*h)
    (td : d.threshold c a) (te : e.threshold c b) :
    d.live r c g a + e.live r c g b ≤ c*c*pairBest d e r l h := by
  have joint (x y : Int) (u : c*x ≤ g) (v : g ≤ c*y) :
      d.live r c g a + e.live r c g b ≤ c*c*(d.value r x y+e.value r x y) := by
    rw [Int.mul_add]
    exact Int.add_le_add (endpoint r pd p u v td.1 td.2) (endpoint r pe p u v te.1 te.2)
  unfold pairBest
  dsimp only
  split
  · obtain ⟨j,w,u,v⟩ := covers p gl gh
    apply Int.le_trans (joint _ _ u v)
    exact Int.mul_le_mul_of_nonneg_left (bestTile _ w) (Int.le_of_lt (Int.mul_pos p p))
  exact joint _ _ gl gh

theorem pairRight (u : Box) (d e : Device) :
    (current u d (some e)).2 =
      up (4*pairBest d e true u.lo.c u.hi.c + (d.pad u+e.pad u)) (400*S) := rfl
theorem pairLeft (u : Box) (d e : Device) :
    (current u d (some e)).1 =
      up (4*pairBest d e false u.lo.a u.hi.a + (d.pad u+e.pad u)) (400*S) := rfl

#print axioms rounded
#print axioms covers
#print axioms bestTile
#print axioms combined
#print axioms pairRight
#print axioms pairLeft
end Delay.Path
