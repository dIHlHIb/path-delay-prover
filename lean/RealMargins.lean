import UniformFace
import Local
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {u : Track} {N : Nat} {A : R}

theorem finiteSigns (n : Nat) (P : ∀ j, j<n → Int → Int → Prop)
    (h : ∀ j m s, Sign s → ∃ n, ∀ L, den n ≤ L → P j m s L) :
    ∃ L, 0<L ∧ ∀ j m s, Sign s → P j m s L := by
  have g (k : Nat) : ∃ n, ∀ L, den n≤L → ∀ j m, j<k → ∀ s, Sign s → P j m s L := by
    induction k with
    | zero => exact ⟨0, fun _ _ _ _ l => by omega⟩
    | succ k ih =>
      obtain ⟨n0,z⟩ := ih
      by_cases e : k<n
      · obtain ⟨a,x⟩ := h k e (-1) (.inl rfl)
        obtain ⟨b,y⟩ := h k e 1 (.inr rfl)
        refine ⟨n0+a+b,?_⟩
        intro L l j m w s sg
        unfold den at *
        by_cases t : j=k
        · subst j; rcases sg with rfl|rfl
          · exact x L (by omega)
          exact y L (by omega)
        exact z L (by omega) j m (by omega) s sg
      exact ⟨n0,fun L l j m _ => z L l j m (by omega)⟩
  obtain ⟨i,w⟩ := g n
  exact ⟨den i,denP i,fun j m => w _ (Int.le_refl _) j m m⟩

theorem Trial.major {rows : List Slab} (h : Trial ok q rows.length u A) :
    Majorants p.m (localMargins (slab p) rows) (trace q u) := by
  refine ⟨mPos ok,?_⟩
  intro k raw es ord pass
  unfold localMargins at pass
  split at pass
  · rename_i eq
    have hk := (List.getElem?_eq_some_iff.mp eq).choose
    obtain ⟨d,pre,post,c⟩ := checked ord pass
    let f : Inspect.Frame := ⟨p,d,k,unpackK p k raw,pre,post⟩
    obtain ⟨L,pos,w⟩ := finiteSigns raw.size
      (fun j m s => works q u k raw j m s (edge f j s))
      (fun _ m _ sg => uniformFace c h hk m sg)
    refine ⟨L,pos,?_⟩
    intro a b ha hb fine g i m s sg
    have z := w i m s sg a b ha hb fine
      (insideFits h.toJoinedRun (by omega) hb (by omega) g)
    refine ⟨edge f i s,c.allEdges m sg,roundedStep (mPos ok) pos fine
      (sideReading h.toJoinedRun q k i (by omega : 0≤a) hb (by omega) sg) ?_ z⟩
    rw [sideReading h.toJoinedRun q k i (by omega : 0≤a-1) (by omega : 0≤b+1) (by omega) sg,
      show a-1+(b+1)=a+b by omega]
  contradiction

theorem outputRead (ok : p.valid=true) (q : Params p) (v : State) :
    obs q p.out v=x v p.n := by
  rw [Layout.output p (positiveN ok)]
  exact stageObs q v (c := .X) ⟨positiveN ok,Nat.le_refl _⟩ trivial

theorem startRead (h : JoinedRun p N u) (q : Params p) (j : Nat) {d : Int} (v : 0<d) :
    reading q u j 0 d=obs q j (initial p) := by
  simpa only [Int.ofNat_zero,Int.zero_mul,Int.add_zero,ratio0,h.start] using
    readAt q u j 0 v (Int.le_refl _) v

theorem knotRead (h : JoinedRun p N u) (q : Params p) :
    AtKnot (trace q u) 0 p.initial := by
  rw [initialEq,Layout.initEq]
  intro j m
  have g := m; rw [Layout.sizes] at g
  obtain ⟨i,c,l,t,en,rfl⟩ := Layout.covers g
  have e : obs q (Layout.index p i c) (initial p)=Z (Layout.initial p i c) := by
    rw [stageObs q _ ⟨l,t⟩ en]
    have z : Y q (initial p) i=0 := by simp [Y,neighbors,startX,mul_zero,add_zero]
    cases c with
    | X => simp only [value,startX,Layout.initial,Z0]
    | Y => simp only [value,z,Layout.initial,Z0]
    | N => exact startZ ⟨l,t⟩
    | W =>
      simp only [value,W,z,quarter,startZ (p := p) (i := i) ⟨l,t⟩,
        Layout.initZ,en.2,beq_self_eq_true,↓reduceIte,V,Layout.initial,Z0]
      cring
  rw [← getElem!_pos (Layout.initialAt p p.n) (Layout.index p i c) m,Layout.knot l t en]
  simp [trace,Values.trace,Wave.readings,wave,startRead h q _ (by decide : (0:Int)<1),
    e,Z1,one_mul,ceil,← ZN,floorZ]

#print axioms Trial.major
#print axioms knotRead
end Delay.Path.Circuit
