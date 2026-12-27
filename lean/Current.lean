import Affine
namespace Delay.Path

variable {u : Box} {d e : Device} {l h t s a b : Int}

theorem oneCurrent (ord : u.ordered = true) (legal : d.legal)
    (pl : 0 ≤ l) (ph : 0 ≤ h) (c : 0 < l+h) (pt : d.threshold (l+h) t)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) :
    d.actual u l h t a b ≤ scaleCurrent a b (l+h) (current u d) := by
  have w (r : Bool) := endpoint r legal c (gateRange ord pl ph r).1 (gateRange ord pl ph r).2 pt.1 pt.2
  have q := deviceBound u pl ph c pt pa pb p
  apply outward pa pb c q
  · have z := ceiling (E := d.pad u) c (w false)
    simpa only [current,Int.add_zero] using z
  have z := ceiling (E := d.pad u) c (w true)
  simpa only [current,Int.add_zero] using z

theorem pairCurrent (ord : u.ordered = true) (pd : d.legal) (pe : e.legal)
    (pl : 0 ≤ l) (ph : 0 ≤ h) (c : 0 < l+h)
    (pt : d.threshold (l+h) t) (ps : e.threshold (l+h) s)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) :
    d.actual u l h t a b + e.actual u l h s a b ≤ scaleCurrent a b (l+h) (current u d (some e)) := by
  have w (r : Bool) := combined r pd pe c (gateRange ord pl ph r).1 (gateRange ord pl ph r).2 pt ps
  have q := deviceBound u pl ph c pt pa pb p
  have y := deviceBound u pl ph c ps pa pb p
  let z := fun r => output d u l h t r + output e u l h s r
  apply outward (x := z false) (y := z true) (E := d.pad u+e.pad u) pa pb c
  · have eq : linearValue a b (z false) (z true) =
        linearValue a b (output d u l h t false) (output d u l h t true) +
        linearValue a b (output e u l h s false) (output e u l h s true) := by
      unfold linearValue z
      rw [Int.mul_add a,Int.mul_add b,(show ∀ a b c d : Int, a+b+(c+d) = a+c+(b+d) by intros; omega),
        Int.mul_add (sq _),Int.mul_add (a+b)]
    rw [eq,Int.mul_add ((l+h)*(l+h)),Int.mul_add (sq (sq _))]
    omega
  · exact ceiling c (w false)
  exact ceiling c (w true)

-- Both switch polarities, with different thresholds and a common gate.
def testGate : Box := ⟨flat 0,flat S⟩
def testDrive := device 1 1 56 (-30,30) (fixed (flat half)) supply
def testRestore := device 1 (-1) 42 (-30,30) (fixed (flat half)) ground
theorem currentExample :
    testDrive.actual testGate 1 2 (3*350*milli) 2 3 +
      testRestore.actual testGate 1 2 (3*360*milli) 2 3 ≤
      scaleCurrent 2 3 3 (current testGate testDrive (some testRestore)) :=
  pairCurrent (by decide) (by left; rfl) (by right; rfl)
    (by decide) (by decide) (by decide) (by unfold Device.threshold; decide) (by unfold Device.threshold; decide)
    (by decide) (by decide) (by decide)

#print axioms oneCurrent
#print axioms pairCurrent
#print axioms currentExample
end Delay.Path
