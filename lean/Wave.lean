import LocalFile
namespace Delay

-- At rational time t/d in slabs, lo and hi are directed readings of
-- the voltage in units 1/(S*n). The observation number is i.
structure Wave where
  lo : Nat → Int → Int → Int → Int
  hi : Nat → Int → Int → Int → Int
  ordered : ∀ i t d n, 0 ≤ t → 0 < d → 0 < n → lo i t d n ≤ hi i t d n
  refineLo : ∀ i t d n u v c, 0 ≤ t → 0 < d → 0 < n → 0 ≤ u → 0 < v → 0 < c →
    t*v = u*d →
    c*lo i t d n ≤ lo i u v (c*n) ∧ lo i u v (c*n) < c*(lo i t d n+1)
  refineHi : ∀ i t d n u v c, 0 ≤ t → 0 < d → 0 < n → 0 ≤ u → 0 < v → 0 < c →
    t*v = u*d →
    c*(hi i t d n-1) < hi i u v (c*n) ∧ hi i u v (c*n) ≤ c*hi i t d n
  tight : ∀ i t d n, 0 ≤ t → 0 < d → 0 < n → hi i t d n ≤ lo i t d n+1

namespace Wave
variable (v : Wave)

def readings : Values :=
  ⟨fun i t d => v.lo i t d (d*d),fun i t d => v.hi i t d (d*d)⟩

theorem coherent : Coherent (v.readings.trace 0 0) := by
  intro k i a b s ha hb p sign c pc
  let n := a+b
  let j := (k:Int)*n+b
  have j0 : 0 ≤ j := Int.add_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt p)) hb
  have z : j*(c*n)=(c*j)*n := by ac_rfl
  have l := v.refineLo i j n (n*n) (c*j) (c*n) (c*c) j0 p (Int.mul_pos p p)
    (Int.mul_nonneg (Int.le_of_lt pc) j0) (Int.mul_pos pc p) (Int.mul_pos pc pc) z
  have h := v.refineHi i j n (n*n) (c*j) (c*n) (c*c) j0 p (Int.mul_pos p p)
    (Int.mul_nonneg (Int.le_of_lt pc) j0) (Int.mul_pos pc p) (Int.mul_pos pc pc) z
  have u : k*(c*a+c*b)+c*b=c*j := by
    unfold j n
    rw [← Int.mul_add,Int.mul_left_comm (k:Int),← Int.mul_add]
  have e : c*a+c*b = c*n := (Int.mul_add _ _ _).symm
  unfold sideVal Values.trace readings
  dsimp only
  rw [u,e,show c*n*(c*n)=c*c*(n*n) by ac_rfl]
  rcases sign with rfl|rfl
  · simp only [show ¬(0:Int)< -1 by decide,↓reduceIte,Int.mul_sub,Int.mul_neg,Int.mul_one]
    rw [Int.mul_add (c*c) _ 1,Int.mul_one] at l
    unfold j n at *
    omega
  exact h

-- A bound on the change in voltage between arbitrary rational times,
-- using independent output precisions. L is in control units per slab.
structure Speed (i : Nat) where
  L : Int
  pos : 0 ≤ L
  zero : ∀ d n, 0 < d → 0 < n → v.lo i 0 d n = 0
  rate : ∀ t d n j e m, 0 ≤ t → 0 < d → 0 < n → 0 ≤ j → 0 < e → 0 < m →
    (m*v.lo i t d n - n*v.lo i j e m - n)*(d*e) ≤ L*(n*m)*absI (t*e-j*d)

#print axioms coherent
end Wave
end Delay
