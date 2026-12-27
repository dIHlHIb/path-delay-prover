import SignedSolve
namespace Delay.Path.RowSystem.Example

def gate (c : Int) : Gate := ⟨.inv,(1000,1000),c,#[(0,0),(0,0)]⟩
def net : Net := ⟨(10000,10000),#[gate 0,gate 100,gate 100],20,true⟩
def bands : Pivots :=
  ⟨#[(0,0),(S,S),(990000000000,990000000000),(989898989898,989898989899)],
   #[(0,0),(989898989898,989898989899),(990000000000,990000000000),(S,S),(0,0)],
   #[(0,0),(989898989898,989898989899),(980000000000,980000000000),
     (989898989898,989898989899),(0,0)]⟩

theorem checked : pivots net = some bands := by
  rw [pivotsEq]; rfl

theorem index (i : Nat) (l : 1 ≤ i) (h : i ≤ net.n) : i=1 ∨ i=2 ∨ i=3 := by
  change i ≤ 3 at h; omega

def rows : RowSystem net where
  A := 1
  C := fun _ => S
  y := fun i => if 1 ≤ i ∧ i ≤ 3 then i+1 else 0
  H := fun i => if i=1 then 2300000000000 else if i=2 then 3600000000000 else 4300000000000
  pos := by decide
  load := by
    intro i l h
    rcases index i l h with rfl|rfl|rfl <;> unfold Within <;> decide +kernel
  law := by
    intro i l h
    rcases index i l h with rfl|rfl|rfl <;> decide +kernel

def source : Sources rows where
  Z := 1
  l := 1
  r := 0
  input := ((0,0),(0,0))
  currents := fun i => ((-((i:Int)+1),-((i:Int)+1)),((i:Int)+2,(i:Int)+2))
  pos := by decide
  left := by decide
  right := by decide
  start := by
    intro s hs
    rcases hs with rfl|rfl <;> decide +kernel
  stop := by decide
  drive := by
    intro i l h s hs
    rcases index i l h with rfl|rfl|rfl <;> rcases hs with rfl|rfl <;> decide +kernel

theorem atMiddle :
    1*rows.y 2 ≤ source.Z*linear source.l source.r (source.result bands 2 1) ∧
    (-1)*rows.y 2 ≤ source.Z*linear source.l source.r (source.result bands 2 (-1)) :=
  ⟨source.solveSigned checked (by decide) (by decide) (Or.inr rfl),
   source.solveSigned checked (by decide) (by decide) (Or.inl rfl)⟩

#print axioms checked
#print axioms rows
#print axioms source
#print axioms atMiddle
end Delay.Path.RowSystem.Example
