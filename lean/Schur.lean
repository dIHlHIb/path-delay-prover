import Path
namespace Delay.Path

-- A reduced row has diagonal d/w and right hand side h/w.
-- At a prescribed boundary, w=0 expresses a known voltage derivative.
structure Message where
  d : Int
  h : Int
  w : Int

namespace Message

def boundary (x : Int) : Message := ⟨1,x,0⟩
def good (a : Message) (c : Int) := 0 ≤ a.w ∧ c*a.w < a.d
def matchesRow (a : Message) (c x y : Int) := a.d*x+c*a.w*y=a.h

def eliminate (a : Message) (c C H : Int) : Message :=
  ⟨C*a.d-c*c*a.w,H*a.d-c*a.h,a.d⟩

theorem known (c x y : Int) : (boundary x).good c ∧ (boundary x).matchesRow c x y := by
  simp [boundary,good,matchesRow]

theorem pivot {a : Message} {c : Int} (z : a.good c) (p : 0 ≤ c) : 0 < a.d :=
  Int.lt_of_le_of_lt (Int.mul_nonneg p z.1) z.2

theorem dominant {a : Message} {c e C : Int} (z : a.good c) (p : 0 ≤ c)
    (h : c+e < C) (H : Int) : (a.eliminate c C H).good e := by
  have w := pivot z p
  have l := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt z.2) p
  have r := Int.mul_lt_mul_of_pos_right h w
  rw [Int.add_mul] at r
  rw [← Int.mul_assoc] at l
  exact ⟨Int.le_of_lt w,by unfold eliminate; dsimp only; omega⟩

theorem substitution {a : Message} {c C e H x y z : Int}
    (l : a.matchesRow c x y) (r : c*x+C*y+e*z=H) :
    (a.eliminate c C H).matchesRow e y z := by
  have b := congrArg (c*·) l
  have q := congrArg (·*a.d) r
  unfold matchesRow eliminate at *
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at b q ⊢
  omega

-- Follow any finite chain in either orientation.
inductive Route : Message → Int → Int → Int → Prop where
  | start (c x y : Int) (p : 0 ≤ c) : Route (boundary x) c x y
  | extend {a : Message} {c C e H x y z : Int} (r : Route a c x y)
      (q : 0 ≤ e) (dom : c+e < C) (law : c*x+C*y+e*z=H) :
      Route (a.eliminate c C H) e y z

theorem along {a : Message} {c x y : Int} (r : Route a c x y) :
    0 ≤ c ∧ a.good c ∧ a.matchesRow c x y := by
  induction r with
  | start c x y p => exact ⟨p,known _ _ _⟩
  | extend _ q dom law ih =>
    exact ⟨q,dominant ih.2.1 ih.1 dom _,substitution ih.2.2 law⟩

def center (a b : Message) (c C e H : Int) : Message :=
  let r := a.eliminate c C H
  ⟨r.d*b.d-e*e*b.w*r.w,r.h*b.d-e*b.h*r.w,r.w*b.d⟩

theorem positiveCenter {a b : Message} {c C e : Int}
    (z : a.good c) (w : b.good e) (p : 0 ≤ c) (q : 0 ≤ e)
    (h : c+e < C) (H : Int) :
    0 < (center a b c C e H).w ∧ 0 < (center a b c C e H).d := by
  have hd := pivot z p
  have he := pivot w q
  have u := (dominant z p h H).2
  have l := Int.mul_lt_mul_of_pos_right u he
  have r := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt w.2) q) (Int.le_of_lt hd)
  rw [← Int.mul_assoc e e,Int.mul_right_comm e b.d] at r
  exact ⟨Int.mul_pos hd he,Int.sub_pos_of_lt (Int.lt_of_le_of_lt r l)⟩

theorem twoSided {a b : Message} {c C e H x y z : Int}
    (l : Route a c x y) (r : Route b e z y) (dom : c+e < C) (law : c*x+C*y+e*z=H) :
    let f := center a b c C e H
    0 < f.w ∧ 0 < f.d ∧ f.d*y=f.h := by
  obtain ⟨p,u,f⟩ := along l
  obtain ⟨q,v,g⟩ := along r
  have j := positiveCenter u v p q dom H
  refine ⟨j.1,j.2,?_⟩
  have m := congrArg (·*b.d) (substitution f law)
  have n := congrArg (fun t => e*t*(a.eliminate c C H).w) g
  unfold matchesRow at m n
  dsimp only [center]
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at m n ⊢
  omega

#print axioms dominant
#print axioms along
#print axioms twoSided
end Message
end Delay.Path
