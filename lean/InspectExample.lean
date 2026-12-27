import InspectArrays
import GateExample
namespace Delay.Path.Snapshot.Example
open Inspect

def raw : Slab := #[ground,ground,supply,ground]

theorem consistent : aligned sample raw := by
  intro i h l
  change i ≤ 1 at l
  have : i=1 := by omega
  subst i
  exact ⟨rfl,rfl,rfl⟩

-- Only the message computation is tested at this point of the field.
-- These constant bands are not intended to pass the strict margin test.
theorem inspection :
    ∃ es pre post zs,
      inspect net bands sample.k raw = some es ∧
      finish net bands sample.k (unpackK net sample.k raw) pre post zs = some es ∧
      Saved (sample.sources (Pass.equations checked).1) bands pre post ∧
      ∀ i, 1 ≤ i → i ≤ net.n → ∀ s, s = -1 ∨ s = 1 →
      s*rows.y i ≤ sample.Z*linear sample.a sample.b
        (middle net bands i s pre post (sample.currentAt i s)) := by
  let es := (inspectK net bands sample.k raw).getD []
  have h : inspect net bands sample.k raw = some es := by
    rw [inspectEq]; rfl
  obtain ⟨pre,post,zs,done,msg,v⟩ := checkedMessages sample consistent checked h
  exact ⟨es,pre,post,zs,h,done,msg,v⟩

#print axioms consistent
#print axioms inspection
end Delay.Path.Snapshot.Example
