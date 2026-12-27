import ReplayK
import Moving
namespace Delay.Path.Decoded

-- Exact netlist parameters of the three bundled examples, including
-- the order of the four threshold offsets of each stack.
def typical (k : Kind) : Gate :=
  ⟨k,(975,1025),80,Array.replicate (if k == .inv then 2 else 4) (-30,30)⟩
def chain : Net :=
  ⟨(9000,11000), (#[Kind.inv,.nand2,.nor2,.nor2,.nand2,.inv,.inv,.inv]).map typical,20,true⟩
def point : Net :=
  ⟨(10000,10000),
    #[⟨.nand2,(1000,1000),0,#[(-10,-10),(0,0),(7,7),(20,20)]⟩,
      ⟨.nor2,(1000,1000),0,#[(11,11),(-9,-9),(0,0),(-6,-6)]⟩],20,true⟩
def inRamp : Net :=
  ⟨(29000,30000),#[⟨.inv,(500,530),0,#[(-25,30),(-30,10)]⟩],32,true⟩

def outputK (p : Net) :=
  p.initialK.size - (1 + p.pair.toNat + (p.stack p.n != 0).toNat +
    (p.pair && p.stack p.n == 1).toNat)
def win (p : Net) (a b : Int) : Window := ⟨outputK p,parts,a,b⟩
theorem winEq (p : Net) (a b : Int) : window p a b = win p a b := by
  unfold window win Net.out outputK
  rw [initialEq]

structure Block (p : Net) (w : Window) (k : Nat) (x : Ends) (j : Nat) (y : Ends) where
  rows : List Slab
  size : rows.length+k=j
  next : ∀ tail, replay (slabK p) w tail j y = true →
    replay (slabK p) w (rows++tail) k x = true

variable {p : Net} {w : Window} {i j k : Nat} {x y z : Ends}

def single (b : Slab) (ok : step (slabK p) i x b && event w i b)
    (h : ends b = y) : Block p w i x (i+1) y :=
  ⟨[b],by simp [Nat.add_comm],fun tail r => by
    simp only [List.cons_append,List.nil_append,replay,ok,↓reduceIte,h]
    exact r⟩

def join (a : Block p w i x j y) (b : Block p w j y k z) : Block p w i x k z :=
  ⟨a.rows++b.rows,by rw [List.length_append]; have := a.size; have := b.size; omega,
    fun tail h => by rw [List.append_assoc]; exact a.next _ (b.next _ h)⟩

theorem accepted {l h : Int} (b : Block p (win p l h) 0 x j y)
    (init : p.initialK = x) (a : 0 < h) (c : l < h) (e : h ≤ (j:Int)*parts) :
    accepts (slab p) (window p l h) p.initial b.rows = true := by
  have ok : replay (slabK p) (win p l h) [] j y = true := by
    simp [replay,win,time,e]
  have q := b.next [] ok
  rw [List.append_nil] at q
  rw [slabEq,winEq,initialEq,init]
  simp only [accepts,win,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨by decide,a⟩,c⟩,q⟩

#print axioms winEq
#print axioms single
#print axioms join
#print axioms accepted
end Delay.Path.Decoded
