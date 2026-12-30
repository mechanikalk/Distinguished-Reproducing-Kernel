import ThermalSpanReach

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Retaining every boundary of a measured sphere is equivalent to
    multiplying its form diagonal by a positive count. Neither sphere
    has to reach the unit. The first boundary already forces the scale. -/
theorem thermal_lift_reach (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (nq : ro_real_square Q e o q) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) (vu : IntrinsicSum Q v u e)
    (pu : ro_positive Q e o u) (xu : am_mul Q e o x u e) :
    (∀ z, SpanReach Q e o q z → SpanReach Q e o v z) ↔
      ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ am_mul Q e o k h x := by
  constructor
  · intro keep
    have first : SpanReach Q e o q t := (thermal_span_rank w qt pt).mpr
      ⟨⟨q,nq,an_swap w qt⟩,e,count_one w,am_one_right w (ad_axis w (am_reverse w ht))⟩
    obtain ⟨_,k,ck,uk⟩ := (thermal_span_rank w vu pu).mp (keep t first)
    have xt := thermal_reassociate w xu uk am_one_left
    exact ⟨k,ck,fun ko => pt.2 ((am_zero w uk).mpr (.inr ko)),
      am_compose w xt (am_reverse w ht) (am_one_right w (ad_axis w xu))⟩
  rintro ⟨k,ck,_,kh⟩ z reach
  obtain ⟨le,i,ci,ti⟩ := (thermal_span_rank w qt pt).mp reach
  have xt := am_compose w kh ht (am_one_right w (ad_axis w kh))
  have uk := thermal_reassociate w (am_reverse w xu) xt am_one_left
  obtain ⟨j,ki,_⟩ := am_total w (ad_axis w kh) i
  exact (thermal_span_rank w vu pu).mpr ⟨le,j,count_mul w ck ci ki,thermal_reassociate w uk ki ti⟩

#print axioms thermal_lift_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
