import Path
namespace Delay.Path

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

def chainData : String := include_str "../data/chain.txt"
def pointData : String := include_str "../data/point.txt"
def rampData : String := include_str "../data/ramp.txt"

-- Large tables of signed margins, evaluated with native_decide.
theorem chain_table : check chain 96101906 139698337 chainData = true := by native_decide
#print axioms chain_table
theorem point_table : check point 41230015 41235697 pointData = true := by native_decide
#print axioms point_table
theorem ramp_table : check inRamp 22012033 24060472 rampData = true := by native_decide
#print axioms ramp_table

-- Numerators over 10^9*m ps. Check the conversion separately by reduction.
theorem times_exact :
    (lower chain 96101906, upper chain 139698337) = (851019060000,1306983370000) ∧
    (lower point 41230015, upper point 41235697) = (312300150000,312356970000) ∧
    (lower inRamp 22012033, upper inRamp 24060472) = (174348957000,241814160000) := by
  decide +kernel
#print axioms times_exact

theorem chain_delay (x : Trace) (h : Models chain x) :
    Physical chain x 851019060000 1306983370000 := by
  have v := checked_delay chain_table h
  obtain ⟨a,b⟩ := Prod.mk.inj times_exact.1
  rw [a,b] at v
  exact v
#print axioms chain_delay

theorem point_delay (x : Trace) (h : Models point x) :
    Physical point x 312300150000 312356970000 := by
  have v := checked_delay point_table h
  obtain ⟨a,b⟩ := Prod.mk.inj times_exact.2.1
  rw [a,b] at v
  exact v
#print axioms point_delay

theorem ramp_delay (x : Trace) (h : Models inRamp x) :
    Physical inRamp x 174348957000 241814160000 := by
  have v := checked_delay ramp_table h
  obtain ⟨a,b⟩ := Prod.mk.inj times_exact.2.2
  rw [a,b] at v
  exact v
#print axioms ramp_delay

#eval (chain.out,point.out,inRamp.out)
#eval (lower chain 96101906,upper chain 139698337,10000*chain.m*parts)
end Delay.Path
