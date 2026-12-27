import CenterFace
import Local
namespace Delay.Spline

variable {r : Margins} {w : Window} {bs : List Slab} {j : Nat} {a : Ends}
  {k : Nat} {b : Slab} {es : List Edge}

theorem count (h : replay r w bs j a = true) (atRow : bs[k]? = some b)
    (ok : r (j+k) b = some es) : es.length = 2*b.size := by
  induction bs generalizing j a k with
  | nil => simp at atRow
  | cons c cs ih =>
    rw [replay] at h
    split at h
    · rename_i v
      cases k with
      | zero =>
        simp at atRow
        subst c
        rw [Nat.add_zero] at ok
        simp only [Bool.and_eq_true,step,ok,beq_iff_eq] at v
        exact v.1.2.1
      | succ k =>
        apply ih h (by simpa using atRow : cs[k]? = some b)
        rw [show j+1+k=j+k.succ by omega]
        exact ok
    contradiction

theorem value (h : accepts r w a bs = true) (atRow : bs[k]? = some b)
    (i : Nat) (s u v : Int) (sign : s = -1 ∨ s = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u+v) :
    sideVal ((through h).wave.readings.trace 0 0) k i u v s =
      s*(center b[i]!).eval u v := by
  obtain ⟨f,g⟩ := (through h).exactValue k i u v hu hv hp
  rw [show (through h).f k i = center b[i]! from here atRow a i] at f g
  rcases sign with rfl|rfl <;> simp [sideVal,f,g]

theorem major {m : Int} (pm : 0 < m) (h : accepts r w a bs = true)
    (openings : ∀ k b es, bs[k]? = some b → r k b = some es →
      ∀ e ∈ es, b.all (fits m e) = true) :
    Majorants m (localMargins r bs) ((through h).wave.readings.trace 0 0) := by
  refine ⟨pm,?_⟩
  intro k b es _ ok
  unfold localMargins at ok
  split at ok
  case isFalse => contradiction
  rename_i atRow
  have len := count ((Bool.and_eq_true _ _).mp h).2 atRow (by simpa using ok : r (0+k) b = some es)
  cases es with
  | nil =>
    simp only [List.length_nil] at len
    refine ⟨1,by decide,?_⟩
    intro u v _ _ _ _ i hi
    omega
  | cons e rest =>
    have spaces := openings k b (e::rest) atRow ok e (List.mem_cons_self ..)
    obtain ⟨M,p,lim⟩ := finiteMax
      (fun i => max (size m e b[i]! (-1)) (size m e b[i]! 1)) b.size
    refine ⟨2*(M+1),by omega,?_⟩
    intro u v hu hv fine _ i hi s sign
    dsimp only
    rw [value h atRow i s u v sign (by omega) hv (by omega),
        value h atRow i s (u-1) (v+1) sign (by omega) (by omega) (by omega),
        getElem!_pos b i hi]
    refine ⟨gap (b[i].side s) (2*m*s) e,?_,?_⟩
    · have eq : gap (b[i].side s) (2*m*s) (gap (b[i].side s) (2*m*s) e) = e := by
        apply Prod.ext <;> simp only [gap] <;> omega
      rw [eq]
      exact List.mem_cons_self ..
    apply estimate sign (Array.all_eq_true.mp spaces i hi) _ (by omega) hu hv fine
    have z := lim i hi
    rw [getElem!_pos b i hi] at z
    rcases sign with rfl|rfl <;> omega

#print axioms count
#print axioms value
#print axioms major
end Delay.Spline
