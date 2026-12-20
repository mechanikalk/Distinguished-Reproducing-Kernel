import ThermalSpanReach
import ThermalMeanOrderPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f v u q i a : X}

/-- A rank is visible through q when the next perpendicular
    comparison is realized and ends at or before q. -/
def WindowRank (Q : X → X → Prop) (e o v u q i : X) : Prop :=
  rc_count Q e o i ∧ ∃ x y, SpanReach Q e o v x ∧ am_mul Q e o u i x ∧
    ProjectionSpan Q e o v x y ∧ RadialLe Q e o y q

/-- At a reached boundary the full steps have exactly the ranks
    below its count. The next endpoint is built from the successor,
    using the positive count gap to keep the step inside the window. -/
theorem thermal_window_rank (w : rw_marked Q e o f M D P)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (reach : SpanReach Q e o v q) (ca : rc_count Q e o a) (ua : am_mul Q e o u a q) :
    WindowRank Q e o v u q i ↔ rc_count Q e o i ∧ ro_less Q e o i a := by
  constructor
  · rintro ⟨ci,_,_,_,ui,span,yq⟩
    exact ⟨ci,(ro_dilate w pu ui ua).mpr
      (thermal_strict_weak w (thermal_span_order w vu pu span).1 yq)⟩
  rintro ⟨ci,ia⟩
  obtain ⟨d,cd,nd,id'⟩ := (roc_gap w ci ca).mp ia
  obtain ⟨b,cb,be⟩ := (rc_cases cd).resolve_left nd
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have ja : RadialLe Q e o j a :=
    ⟨b,roc_nonnegative w cb,an_swap w (az_rotate w be (an_swap w ij) (an_swap w id'))⟩
  obtain ⟨x,ui,_⟩ := am_total w (ad_axis w ua) i
  obtain ⟨y,uj,_⟩ := am_total w (ad_axis w ua) j
  have xu := ag_distrib w ij ui (am_one_right w (ad_axis w ua)) uj
  have yq := thermal_le_scale w pu.1 ja uj ua
  have ye := thermal_le_trans w yq ((thermal_span_rank w vu pu).mp reach).1
  have xv := thermal_le_cancel w (an_swap w xu) (an_swap w vu) ye
  have xe := thermal_le_trans w xv (show RadialLe Q e o v e from ⟨u,pu.1,vu⟩)
  exact ⟨ci,x,y,(thermal_span_rank w vu pu).mpr ⟨xe,i,ci,ui⟩,ui,
    (thermal_span_iff w vu pu).mpr ⟨ro_product w pu.1 (roc_nonnegative w ci) ui,xv,xu⟩,yq⟩

#print axioms WindowRank
#print axioms thermal_window_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
