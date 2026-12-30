import ThermalSpanReach
import ThermalRatioGap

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

/-- An arbitrary reading on the compact shell gives a member of
    the generated grid precisely when its value is a count. -/
theorem thermal_span_grid (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ph : ro_positive Q e o h) (ht : am_mul Q e o h t e)
    (tm : am_mul Q e o t m q) (ta : am_mul Q e o t a x) :
    SpanGrid Q e o q x ↔ ShellProjection Q e o m a ∧ rc_count Q e o a := by
  constructor
  · rintro ⟨reach,y,span⟩
    obtain ⟨nx,le,_⟩ := (thermal_span_iff w qt pt).mp span
    obtain ⟨_,i,ci,ti⟩ := (thermal_span_rank w qt pt).mp reach
    exact ⟨(thermal_span_scale w pt ph ht tm ta).mpr ⟨nx,le⟩,
      count_move w ci ((am_cancel w pt.2 ti ta).mpr am_refl)⟩
  rintro ⟨obs,ca⟩
  obtain ⟨nx,le⟩ := (thermal_span_scale w pt ph ht tm ta).mp obs
  obtain ⟨y,xt⟩ := (an_group w).reversible.toProbeSum.total x t
  have span := (thermal_span_iff w qt pt).mpr ⟨nx,le,xt⟩
  exact ⟨(thermal_span_rank w qt pt).mpr
    ⟨thermal_weak (thermal_span_order w qt pt span).2.1,a,ca,ta⟩,y,span⟩

theorem thermal_span_move (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (span : ProjectionSpan Q e o q x y) (xa : SameRow Q x a) :
    ProjectionSpan Q e o q a y := by
  obtain ⟨nx,le,xt⟩ := (thermal_span_iff w qt pt).mp span
  exact (thermal_span_iff w qt pt).mpr ⟨ro_transport w nx xa,
    thermal_le_trans w (thermal_le_same w (am_rev xa)) le,(ag_rows w xa am_refl am_refl).mp xt⟩

theorem thermal_grid_move (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (grid : SpanGrid Q e o q x) (xa : SameRow Q x a) :
    SpanGrid Q e o q a := by
  obtain ⟨reach,y,span⟩ := grid
  obtain ⟨le,i,ci,ti⟩ := (thermal_span_rank w qt pt).mp reach
  exact ⟨(thermal_span_rank w qt pt).mpr ⟨thermal_le_trans w (thermal_le_same w (am_rev xa)) le,
    i,ci,am_move w ti am_refl am_refl xa⟩,y,thermal_span_move w qt pt span xa⟩

#print axioms thermal_span_grid
#print axioms thermal_span_move
#print axioms thermal_grid_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
