import ThermalRadialOrder
import ThermalWeightPair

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

/-- A power difference measured per unit of a positive count.
    The numerator can have either sign. -/
def CountMean (Q : X → X → Prop) (e o x m a : X) : Prop :=
  ∃ y p, rpow_at Q e o x m y ∧ am_mul Q e o m a p ∧ IntrinsicSum Q e p y

/-- Read the difference between two consecutive means. -/
def MeanStep (Q : X → X → Prop) (e o x m d : X) : Prop :=
  ∃ s a b, IntrinsicSum Q m e s ∧ CountMean Q e o x m a ∧
    CountMean Q e o x s b ∧ IntrinsicSum Q a d b

theorem thermal_count_mean (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (cm : rc_count Q e o m) (pm : ro_positive Q e o m) :
    ∃ a, Aligned Q e a ∧ CountMean Q e o x m a := by
  obtain ⟨y,ry,my,_⟩ := rpow_total w rx cm
  obtain ⟨p,ep⟩ := (an_group w).reversible.onto e y
  have rm := am_star_axis w (rc_self w cm)
  obtain ⟨a,ap⟩ := ap_divide w rm (az_diff_axis w am_unit ry ep) pm.2
  exact ⟨a,ad_axis w ap,y,p,my,aq_comm w ap rm,ep⟩

theorem thermal_mean_same (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (ms : SameRow Q m s)
    (ma : CountMean Q e o x m a) (sb : CountMean Q e o x s b) :
    SameRow Q a b := by
  obtain ⟨y,p,my,mp,ep⟩ := ma
  obtain ⟨z,q,sz,sq,eq'⟩ := sb
  have yz := rpow_congr w my sz am_refl ms
  exact (am_cancel w pm.2 mp (am_move w sq (am_rev ms) am_refl am_refl)).mpr
    ((an_group w).cancel ep eq' yz)

theorem thermal_mean_step (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (cm : rc_count Q e o m) (pm : ro_positive Q e o m) :
    ∃ d, Aligned Q e d ∧ MeanStep Q e o x m d := by
  obtain ⟨s,ms⟩ := (an_group w).reversible.toProbeSum.total m e
  obtain ⟨a,ra,ma⟩ := thermal_count_mean w rx cm pm
  obtain ⟨b,rb,sb⟩ := thermal_count_mean w rx (rc_succ cm ms) (ro_rise w pm.1 (ro_unit w) ms)
  obtain ⟨d,ad⟩ := (an_group w).reversible.onto a b
  exact ⟨d,az_diff_axis w ra rb ad,s,a,b,ms,ma,sb,ad⟩

theorem thermal_mean_step_same (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (mn : SameRow Q m n)
    (md : MeanStep Q e o x m d) (nh : MeanStep Q e o x n h) : SameRow Q d h := by
  obtain ⟨s,a,b,ms,ma,sb,ad⟩ := md
  obtain ⟨t,u,v,nt,nu,tv,uh⟩ := nh
  have st := (an_group w).single ((ag_rows w mn am_refl am_refl).mp ms) nt
  have au := thermal_mean_same w pm mn ma nu
  have bv := thermal_mean_same w (ro_rise w pm.1 (ro_unit w) ms) st sb tv
  exact (an_group w).cancel ((ag_rows w au am_refl am_refl).mp ad) uh bv

#print axioms CountMean
#print axioms MeanStep
#print axioms thermal_count_mean
#print axioms thermal_mean_same
#print axioms thermal_mean_step
#print axioms thermal_mean_step_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
