import Contained
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {N k i : Nat} {u : Track} {A r : R}

def diff (q : Params p) (j : Nat) (a : State) := obs q j a-obs q j (fun _ => 0)
theorem affine (q : Params p) (j : Nat) (a b : State) (D : R) :
    D*(obs q j a-obs q j b)=diff q j (fun i => D*(a i-b i)) := by
  simp only [diff,obs]
  cases (Layout.pin p p.n j).kind <;>
    simp only [value,W,Y,quarter,neighbors,x,z] <;> cring

theorem fieldX (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (m : i≤p.n+1) :
    x (field ok q k u) i=velocity ok q k u i*inv (Z p.m) := by
  unfold x field
  rw [show 2*i/2=i by omega,if_pos (by omega : 2*i%2=0)]
  split
  · rfl
  rw [show i=p.n+1 by omega,show velocity ok q k u (p.n+1)=0 from (matrix ok q).stop _ _,zero_mul]

theorem fieldN (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (a : Stage p i) :
    z (field ok q k u) i=q.node k u i*inv (Z p.m) := by
  obtain ⟨l,m⟩ := a
  unfold z field
  rw [show (2*i+1)/2=i by omega,if_pos m,if_neg (by omega : ¬(2*i+1)%2=0),if_neg (by omega : i≠0)]

theorem fieldY (ok : p.valid=true) (q : Params p) (k : Nat) (u : State) (a : Stage p i) :
    Y q (field ok q k u) i=q.source k u i*inv (q.C i)*inv (Z p.m) := by
  have m := a.2
  rw [Y,neighbors,fieldX _ _ _ _ (by omega),fieldX _ _ _ _ (by omega),fieldX _ _ _ _ (by omega)]
  rw [← law ok q k u a]
  exact lc (invE (q.load ok a).good) (-velocity ok q k u i*inv (Z p.m)) (by cring)

theorem plusNode (q : Params p) (k : Nat) (u : State) (n : p.stack i≠0) :
    q.source k u i 3=q.source k u i+quarter (q.node k u i) := by
  have g : quarter (q.node k u i) = q.source k u i 2 := by
    apply Fld.cancel (ne_of_gt four)
    rw [quarterEq,Params.node,if_neg (by simpa using n : ¬ (p.stack i==0)=true)]
    exact lc (invE Vp) (Z 4*q.source k u i 2) (by cring)
  rw [g]
  simp only [Params.source,Local.current,show ¬(3:Nat)=2 by decide,show ¬(0:Nat)=2 by decide,
    show ¬(0:Nat)=3 by decide,↓reduceIte]
  cring

theorem physical (ok : p.valid=true) (q : Params p) (k : Nat) (u : State)
    (j : Nat) (m : j<Layout.off p p.n) :
    Z p.m*diff q j (field ok q k u)=deriv ok q k u j := by
  obtain ⟨i,c,l,h,w,e⟩ := Layout.covers m
  subst j
  have a : Stage p i := ⟨l,h⟩
  rw [diff,stageObs q _ a w,stageObs q _ a w]
  simp only [deriv,(Layout.loc l h w).2]
  have g := invE (zp (mPos ok))
  have z0 : Y q (fun _ => 0) i=0 := by unfold Y neighbors x; cring
  cases c with
  | X =>
    rw [value,value,rate,fieldX _ _ _ _ (by omega)]
    unfold x
    exact lc g (velocity ok q k u i) (by cring)
  | N =>
    rw [value,value,rate,fieldN _ _ _ _ a]
    unfold z
    exact lc g (q.node k u i) (by cring)
  | Y =>
    rw [value,value,rate,z0,fieldY _ _ _ _ a]
    exact lc g (q.source k u i*inv (q.C i)) (by cring)
  | W =>
    have n : p.stack i≠0 := by have := w.2; omega
    rw [value,value,rate,W,W,fieldY _ _ _ _ a,z0,fieldN _ _ _ _ a,plusNode _ _ _ n]
    unfold z
    refine lc g ((q.source k u i+quarter (q.node k u i))*inv (q.C i)) ?_
    unfold quarter; cring

theorem limObs (q : Params p) (j : Nat) {X : Nat → State} {v : State}
    (h : ∀ i, Lim (fun n => X n i) (v i)) :
    Lim (fun n => obs q j (X n)) (obs q j v) := by
  have Yl (i) : Lim (fun n => Y q (X n) i) (Y q v i) :=
    (h _).add ((((h _).smul _).add ((h _).smul _)).smul _)
  simp only [obs]
  cases (Layout.pin p p.n j).kind with
  | X => exact h _
  | N => exact h _
  | Y => exact Yl _
  | W => exact (Yl _).add (((limSub (h _) (limC _)).smul _).smul _)

namespace Trial
variable (h : Trial ok q N u A) (hk : k<N)
include h hk
theorem speed : ∃ B, 0 ≤ B ∧ Slow 0 1 (u k) B := by
  obtain ⟨B,K,g⟩ := bounded ok q k h.posA
  exact ⟨B,g.bp,by simpa only [add_zero] using (h.eqn k hk).slow g⟩

theorem limit {t : Nat → R} (m : ∀ n, UnitI (t n)) (a : UnitI r)
    (l : Lim t r) (j : Nat) :
    Lim (fun n => obs q j (u k (t n))) (obs q j (u k r)) := by
  obtain ⟨B,_,g⟩ := h.speed hk
  exact limObs _ _ (limSlow g l a m)

theorem secant {t v : Nat → R} {d : Nat → Int}
    (a : UnitI r) (l : Lim t r) (m : ∀ n, Seg 0 1 (t n) (v n))
    (big : ∀ n, den n ≤ d n) (step : ∀ n, Z (d n)*(v n-t n)=1) (j : Nat) :
    Lim (fun n => Z (d n)*(obs q j (u k (v n))-obs q j (u k (t n))))
      (diff q j (auxiliary ok q k A (u k r))) := by
  obtain ⟨B,K,g⟩ := bounded ok q k h.posA
  have y := limSecant g (h.eqn _ hk) l a m big step
  simp only [affine,diff]
  exact limSub (limObs q j (X := fun n i => Z (d n)*(u k (v n) i-u k (t n) i)) y) (limC _)

#print axioms limit
#print axioms secant
end Trial
#print axioms physical
end Delay.Path.Circuit
