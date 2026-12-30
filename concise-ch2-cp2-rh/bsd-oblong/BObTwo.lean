import BObRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At two the mask removes the original coefficient. Each divisor
    pass adds the unit once, so the second running sum reads two
    plus the depth on every representative. -/
theorem bob_two (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (two : IntrinsicSum Q e e r) (prime : CountPrime Q e o r)
    (hit : CountDvd Q e o r h) (total : BOTotal Q e o G r y) :
    IntrinsicSum Q r i y := by
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have blank : BUCoeff Q e o A B h r o := bu_at w prime (.inl ⟨hit,am_refl⟩) (am_null w)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨z,ri⟩ := (an_group w).reversible.toProbeSum.total r i
  have zy := bk_same w (bo_sum_data w data) (bo_second w two one blank path ri) total
  exact (ag_rows w am_refl am_refl zy).mp ri

/-- Each positive index through two divides both adjacent products.
    The first contains two and the second contains two plus two. -/
theorem bob_divides (w : rw_marked Q e o f M D P) {M' : X}
    (two : IntrinsicSum Q e e r) (rs : IntrinsicSum Q r e s) (st : IntrinsicSum Q s e t)
    (rs' : am_mul Q e o r s N) (st' : am_mul Q e o s t M')
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dr : Within Q e o d r) :
    CountDvd Q e o d N ∧ CountDvd Q e o d M' := by
  have hr := rc_succ (count_one w) two
  have hs := rc_succ hr rs
  have ht := rc_succ hs st
  rcases hs_row_cases w d e with de|ne
  · exact ⟨⟨N,count_mul w hr hs rs',am_move w am_one_left (am_rev de) am_refl am_refl⟩,
      ⟨M',count_mul w hs ht st',am_move w am_one_left (am_rev de) am_refl am_refl⟩⟩
  have rd := count_bound_antisymm w (bh_two w two hd nd ne) dr
  have rt := (ri_double w two).mpr (az_rotate w rs two st)
  have dt : CountDvd Q e o d t := ⟨r,hr,am_move w rt rd am_refl am_refl⟩
  exact ⟨⟨s,hs,am_move w rs' rd am_refl am_refl⟩,
    cd_trans w dt ⟨s,hs,aq_comm w st' (cd_axis w ht)⟩⟩

#print axioms bob_two
#print axioms bob_divides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
