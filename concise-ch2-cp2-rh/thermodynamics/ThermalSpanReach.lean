import ThermalProjectionSpan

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

/-- The endpoints generated from the origin by the two perpendicular
    readings. Each step may use any witnesses on the two spheres. -/
def SpanReach (Q : X → X → Prop) (e o q y : X) : Prop :=
  ∀ R : X → Prop, (∀ a, SameRow Q a o → R a) →
    (∀ a b, R a → ProjectionSpan Q e o q a b → R b) → R y

/-- Only starting endpoints at which another reading is possible. -/
def SpanGrid (Q : X → X → Prop) (e o q x : X) : Prop :=
  SpanReach Q e o q x ∧ ∃ y, ProjectionSpan Q e o q x y

theorem thermal_span_next (reach : SpanReach Q e o q x)
    (span : ProjectionSpan Q e o q x y) : SpanReach Q e o q y :=
  fun _ start step => step x y (reach _ start step) span

theorem thermal_span_rank (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t) :
    SpanReach Q e o q y ↔ RadialLe Q e o y e ∧
      ∃ i, rc_count Q e o i ∧ am_mul Q e o t i y := by
  have rt := am_star_axis w (ro_self w pt.1)
  have unit := am_one_right w rt
  constructor
  · intro reach
    refine reach (fun z => RadialLe Q e o z e ∧ ∃ i, rc_count Q e o i ∧ am_mul Q e o t i z) ?_ ?_
    · intro a ao
      exact ⟨⟨e,(ro_unit w).1,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩,
        o,rc_null am_refl,am_move w (am_zero_right w rt) am_refl am_refl (am_rev ao)⟩
    rintro a b ⟨_,i,ci,ti⟩ span
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    obtain ⟨_,tj,_⟩ := am_total w rt j
    have at' := (thermal_span_iff w qt pt).mp span
    exact ⟨(thermal_span_order w qt pt span).2.2,j,rc_succ ci ij,
      am_move w tj am_refl am_refl ((an_group w).single (ag_distrib w ij ti unit tj) at'.2.2)⟩
  rintro ⟨le,i,ci,ti⟩
  refine rc_induct ci (fun k => ∀ z, am_mul Q e o t k z → RadialLe Q e o z e →
    SpanReach Q e o q z) ?_ ?_ y ti le
  · intro k ko z tk _ _ start _
    exact start z (am_congr w tk (am_zero_right w rt) am_refl ko)
  intro k l ck prior kl z tl ze
  obtain ⟨u,tk,_⟩ := am_total w rt k
  have ut := ag_distrib w kl tk unit tl
  have uq := thermal_le_cancel w (an_swap w ut) (an_swap w qt) ze
  have ue := thermal_le_trans w uq (show RadialLe Q e o q e from ⟨t,pt.1,qt⟩)
  exact thermal_span_next (prior u tk ue) ((thermal_span_iff w qt pt).mpr
    ⟨ro_product w pt.1 (roc_nonnegative w ck) tk,uq,ut⟩)

/-- The chain reaches the unit exactly on recovered count shells. -/
theorem thermal_span_return_iff (w : rw_marked Q e o f M D P)
    (em : IntrinsicSum Q e m h) (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) :
    SpanReach Q e o q e ↔ rc_count Q e o m := by
  constructor
  · intro reach
    obtain ⟨_,i,ci,ti⟩ := (thermal_span_rank w qt pt).mp reach
    have ch := count_move w ci ((am_cancel w pt.2 ti (am_reverse w ht)).mpr am_refl)
    have nh : ¬ SameRow Q h o := fun ho => am_one_live w ((am_zero w ht).mpr (.inl ho))
    obtain ⟨a,ca,ae⟩ := (rc_cases ch).resolve_left nh
    exact count_move w ca ((an_group w).cancel (an_swap w ae) em am_refl)
  intro cm
  exact (thermal_span_rank w qt pt).mpr
    ⟨thermal_le_same w am_refl,h,rc_succ cm (an_swap w em),am_reverse w ht⟩

#print axioms SpanReach
#print axioms SpanGrid
#print axioms thermal_span_next
#print axioms thermal_span_rank
#print axioms thermal_span_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
