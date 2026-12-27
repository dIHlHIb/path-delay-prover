import ReadWave
import Instances
namespace Delay

theorem waveWindow {m : Int} {r : Margins} {w : Window} {v : Wave}
    {a : Ends} {bs : List Slab} (p : 0 < w.parts) (s : v.Speed w.out)
    (ok : accepts r w a bs = true)
    (maj : Majorants m r (v.readings.trace 0 0))
    (start : AtKnot (v.readings.trace 0 0) 0 a) :
    ∃ (f : First (s.signal w.parts p)) (l h : Int), FirstTouch _ f ∧ f.Round l h ∧
      w.early ≤ l ∧ h ≤ w.late :=
  enclosing ok v.coherent maj start (s.reads _ p)

namespace Path

theorem waveDelay {p : Net} {a b : Int} {data : String} {v : Wave}
    (ok : check p a b data = true) (s : v.Speed p.out)
    (maj : ∀ bs, readRows p.initial data false = some bs →
      Majorants p.m (localMargins (slab p) bs) (v.readings.trace 0 0))
    (start : AtKnot (v.readings.trace 0 0) 0 p.initial) :
    ∃ (f : First (s.signal parts (by decide))) (l h : Int), FirstTouch _ f ∧ f.Round l h ∧
      a ≤ l ∧ h ≤ b ∧ RealBounds p f (lower p a) (upper p b) :=
  acceptedFile ok v.coherent maj start (s.reads _ (by decide))

namespace Decoded

theorem waveRamp {v : Wave} (s : v.Speed inRamp.out)
    (maj : Majorants inRamp.m (localMargins (slab inRamp) rampRows.rows) (v.readings.trace 0 0))
    (start : AtKnot (v.readings.trace 0 0) 0 inRamp.initial) :
    ∃ f : First (s.signal parts (by decide)), FirstTouch _ f ∧
      RealBounds inRamp f 174348957000 241814160000 :=
  checkedRamp v.coherent maj start (s.reads _ (by decide))

theorem wavePoint {v : Wave} (s : v.Speed point.out)
    (maj : Majorants point.m (localMargins (slab point) pointRows.rows) (v.readings.trace 0 0))
    (start : AtKnot (v.readings.trace 0 0) 0 point.initial) :
    ∃ f : First (s.signal parts (by decide)), FirstTouch _ f ∧
      RealBounds point f 312300150000 312356970000 :=
  checkedPoint v.coherent maj start (s.reads _ (by decide))

#print axioms waveRamp
#print axioms wavePoint
end Decoded
#print axioms waveDelay
end Path
#print axioms waveWindow
end Delay
