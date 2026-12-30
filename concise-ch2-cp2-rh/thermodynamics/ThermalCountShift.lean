import ThermalCurveStep
import ThermalCalibration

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

/-- Compare the lower channel with the side of the square.
    The interval changes that channel by h plus half a unit. -/
theorem thermal_side_shift (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (ra : am_mul Q e o r a e)
    (he : IntrinsicSum Q h e H) (hH : IntrinsicSum Q h H l)
    (cl : IntrinsicSum Q c l C) (rf : am_mul Q e o r F p) (ep : IntrinsicSum Q e p c)
    (rn : am_mul Q e o r N q) (eq : IntrinsicSum Q e q C)
    (ha : IntrinsicSum Q h a x) : IntrinsicSum Q F x N := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,hu⟩ := plus h h
  have ue := (rc_add_step w he hu).mp hH
  obtain ⟨_,rx,_⟩ := am_total w (ad_axis w ra) x
  have rl := am_move w rx am_refl am_refl ((an_group w).single
    (ag_distrib w ha (thermal_twice w two hu) ra rx) ue)
  have pl := an_swap w (az_difference w cl eq ep)
  obtain ⟨z,fx⟩ := plus F x
  obtain ⟨_,rz,_⟩ := am_total w (ad_axis w ra) z
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  exact (ag_rows w am_refl am_refl ((am_cancel w pr.2 rz rn).mpr
    ((an_group w).single (ag_distrib w fx rf rl rz) pl))).mp fx

/-- The remaining change is forced by the common curvature channel.
    A third of the first displacement corrects the interval weight. -/
theorem thermal_report_shift (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o s) (sb : am_mul Q e o s b a)
    (ha : IntrinsicSum Q h a x) (fx : IntrinsicSum Q F x N)
    (sa : am_mul Q e o s A g) (fg : IntrinsicSum Q F g j)
    (sA : am_mul Q e o s G k) (nk : IntrinsicSum Q N k J)
    (sw : am_mul Q e o s c v) (hv : IntrinsicSum Q h v t)
    (jt : IntrinsicSum Q j t J) (al : IntrinsicSum Q A W G) :
    IntrinsicSum Q W b c := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,sW,_⟩ := am_total w (ad_axis w sb) W
  have gp := ag_distrib w al sa sW sA
  obtain ⟨u,xp⟩ := plus x p
  have ut := (an_group w).cancel (raq_medial w fx gp fg xp nk) jt am_refl
  obtain ⟨z,pa⟩ := plus p a
  have hz := az_rotate w ha (an_swap w pa) ((ag_rows w am_refl am_refl ut).mp xp)
  obtain ⟨q,wb⟩ := plus W b
  obtain ⟨_,sq,_⟩ := am_total w (ad_axis w sb) q
  have pv := (ag_rows w am_refl am_refl ((an_group w).cancel hz hv am_refl)).mp pa
  exact (ag_rows w am_refl am_refl ((am_cancel w ps.2 sq sw).mpr
    ((an_group w).single (ag_distrib w wb sW sb sq) pv))).mp wb

#print axioms thermal_side_shift
#print axioms thermal_report_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
