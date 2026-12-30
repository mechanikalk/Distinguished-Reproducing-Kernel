import ThermalChannelReports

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Compare the two orders against a single reference multiplier
    R with R+d=1. If its loss is dY, every other loss is forced
    by that same Y. The other multiplier may be the identity. -/
theorem thermal_channel_recover (w : rw_marked Q e o f M D P)
    (rd : IntrinsicSum Q R d e) (nd : ¬ SameRow Q d o)
    (dy : am_mul Q e o d Y I)
    (rv : am_mul Q e o R i j) (ri : am_mul Q e o r I k)
    (ij : IntrinsicSum Q I j t) (ik : IntrinsicSum Q i k t) :
    ChannelLoss Q e o r Y i := by
  obtain ⟨v,dv,_⟩ := am_total w (ad_axis w dy) i
  have jv := ad_right w (an_group w) rd rv dv am_one_left
  have kv := az_difference w ik (an_swap w ij) jv
  obtain ⟨s,rs,_⟩ := am_total w (ad_axis w ri) Y
  have ds := raq_cross w rs dy ri
  obtain ⟨u,si⟩ := (an_group w).reversible.toProbeSum.total s i
  obtain ⟨p,dp,_⟩ := am_total w (ad_axis w dy) u
  have eq := (am_cancel w nd dp dy).mpr
    ((an_group w).single (ag_distrib w si ds dv dp) kv)
  exact ⟨s,rs,(ag_rows w am_refl am_refl eq).mp si⟩

/-- The loss formula by itself gives composition over any product. -/
theorem thermal_channel_compose (w : rw_marked Q e o f M D P)
    (rr : am_mul Q e o R r t)
    (one : ChannelLoss Q e o R Y I) (two : ChannelLoss Q e o r Y i)
    (both : ChannelLoss Q e o t Y J) :
    ∃ j, am_mul Q e o R i j ∧ IntrinsicSum Q I j J := by
  obtain ⟨p,rp,pi⟩ := one
  obtain ⟨q,rq,qi⟩ := two
  obtain ⟨s,ts,sj⟩ := both
  obtain ⟨j,rj,_⟩ := am_total w (ad_axis w rr) i
  obtain ⟨h,ih⟩ := (an_group w).reversible.toProbeSum.total I j
  obtain ⟨u,tu,uh⟩ := thermal_transport_loss w rr rp pi rq qi rj ih
  have eq := (an_group w).cancel
    ((ag_rows w (am_congr w tu ts am_refl am_refl) am_refl am_refl).mp uh) sj am_refl
  exact ⟨j,rj,(ag_rows w am_refl am_refl eq).mp ih⟩

/-- Multipliers of each measured pair are on the scalar axis. -/
theorem thermal_channel_axis (w : rw_marked Q e o f M D P)
    (meas : MeasuredChannels Q e o K L a b R S) : Aligned Q e R ∧ Aligned Q e S := by
  obtain ⟨_,_,_,_,step⟩ := meas
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,db,cb,_,_,ve,vc,_⟩ := step
  exact ⟨am_closed w ve (rpow_axis w db),am_closed w vc (rpow_axis w cb)⟩

#print axioms thermal_channel_recover
#print axioms thermal_channel_compose
#print axioms thermal_channel_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
