import Trapping
import ReadWave
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Delay.Path.Circuit

variable {p : Net} {ok : p.valid=true} {q : Params p} {u : Track} {N : Nat} {A : R}

theorem Trial.commonSpeed (h : Trial ok q N u A) :
    ∃ L : Int, 0≤L ∧ ∀ k, Slow 0 1 (u k) (Z L) := by
  have mono (i : Nat) (a b : R) (g : a≤b) (v : Slow 0 1 (u i) a) : Slow 0 1 (u i) b :=
    fun r s l j => tr (v r s l j) (ml (sub_nonneg l.ord) g)
  obtain ⟨B,_,w⟩ := Flow.finite N mono (fun _ => h.speed)
  obtain ⟨L,e⟩ := arch B
  rw [← natZ] at e
  refine ⟨L,by omega,?_⟩
  intro k
  by_cases z : k<N
  · exact mono k _ _ e (w k z)
  intro a b l j
  rw [h.tail k (by omega) _ l.left,h.tail k (by omega) _ l.right,az]
  exact mn (sub_nonneg l.ord) (znn (by omega))

variable (ok : p.valid=true) (q : Params p) (h : JoinedRun p N u)
  {L : Int} (g : ∀ k, Slow 0 1 (u k) (Z L))
include ok h g
theorem change (t d : Int) (ht : 0≤t) (hd : 0<d) :
    abs (reading q u p.out (t+1) d-reading q u p.out t d)≤inv (Z d)*Z L := by
  obtain ⟨k,b,l,m,rfl⟩ := Spline.locate t d ht hd
  rw [Int.add_assoc,readClosed h q _ k hd (by omega) (by omega),readAt q u _ k hd l m,
    outputRead ok,outputRead ok]
  have a : Seg 0 1 (ratio b d) (ratio (b+1) d) := by
    refine ⟨(ratioI hd l (by omega)).1,cut (zp hd) ?_,(ratioI hd (by omega : 0≤b+1) (by omega)).2⟩
    rw [ratioE _ hd,ratioE _ hd]; exact zle (by omega)
  have z := g k _ _ a (2*p.n)
  rw [show ratio (b+1) d-ratio b d=inv (Z d) by unfold ratio; rw [ZA,Z1]; cring] at z
  exact z

theorem distance (d t : Int) (hd : 0<d) (ht : 0≤t) (j : Nat) :
    abs (reading q u p.out (t+j) d-reading q u p.out t d) ≤ Z j*(inv (Z d)*Z L) := by
  induction j with
  | zero => rw [Int.ofNat_zero,Int.add_zero,az,Z0,zero_mul]; exact refl _
  | succ j ih =>
    rw [Int.ofNat_succ,← Int.add_assoc,ZA,Z1,add_mul,one_mul,add_comm (Z j*_)]
    exact span (change (ok := ok) q h g (t+j) d (by omega) hd) ih

theorem outputRate (t d j e : Int) (ht : 0≤t) (hd : 0<d) (hj : 0≤j) (he : 0<e) :
    Z (d*e)*(reading q u p.out t d-reading q u p.out j e) ≤ Z L*Z (absI (t*e-j*d)) := by
  have pde := Int.mul_pos hd he
  rw [← readScale q u _ t ht hd he,← readScale q u _ j hj he hd,Int.mul_comm e d]
  have z : abs (reading q u p.out (t*e) (d*e)-reading q u p.out (j*d) (d*e)) ≤
      Z (absI (t*e-j*d))*(inv (Z (d*e))*Z L) := by
    by_cases l : j*d ≤ t*e
    · have a := distance (ok := ok) q h g (d*e) (j*d) pde
        (Int.mul_nonneg hj (Int.le_of_lt hd)) (t*e-j*d).toNat
      rw [show j*d+((t*e-j*d).toNat:Int)=t*e by omega,
        show ((t*e-j*d).toNat:Int) = absI (t*e-j*d) by unfold absI; omega] at a
      exact a
    have a := distance (ok := ok) q h g (d*e) (t*e) pde
      (Int.mul_nonneg ht (Int.le_of_lt he)) (j*d-t*e).toNat
    rw [show t*e+((j*d-t*e).toNat:Int)=j*d by omega,
      show ((j*d-t*e).toNat:Int) = absI (t*e-j*d) by unfold absI; omega] at a
    exact reverse a
  exact tr (ml (nn (zp pde)) (tr (mag _) z))
    (eqle (lc (invE (zp pde)) (Z L*Z (absI (t*e-j*d))) (by cring)))

omit ok h g in
theorem Trial.outputSpeed {ok : p.valid=true} {q : Params p} (a : Trial ok q N u A) : ∃ s : (wave q u).Speed p.out, ∀ k, Slow 0 1 (u k) (Z s.L) := by
  obtain ⟨M,b,w⟩ := a.commonSpeed
  refine ⟨⟨M,b,?_,?_⟩,w⟩
  · intro d n hd _
    change floor (Z n*reading q u _ 0 d)=0
    rw [startRead a.toJoinedRun q _ hd,outputRead ok,startX,mul_zero]
    exact Z0 ▸ floorZ 0
  intro t d n j e m ht hd hn hj he hm
  have v := outputRate (ok := ok) q a.toJoinedRun w t d j e ht hd hj he
  apply ofZ
  simp only [wave,ZM,ZS]
  rw [ZM] at v
  exact lin2 (ml (mn (nn (zp hn)) (nn (zp hm))) v)
    (ml (mn (nn (zp hd)) (nn (zp he)))
      (add_le_add (ml (nn (zp hm)) (floorSpec (Z n*reading q u p.out t d)).1)
                  (ml (nn (zp hn)) (nn (floorSpec (Z m*reading q u p.out j e)).2)))) (by cring)

#print axioms Trial.outputSpeed
end Delay.Path.Circuit
