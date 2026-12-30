import ThermalNormalFit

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

/-- Move the half comparison back to the two original counts. -/
theorem thermal_count_half (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (av : am_mul Q e o a v c) :
    IntrinsicSum Q v v e ↔ IntrinsicSum Q c c a := by
  have ae := am_one_right w (ad_axis w av)
  constructor
  · intro vv
    exact ag_distrib w vv av av ae
  intro cc
  obtain ⟨x,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  obtain ⟨y,ax,_⟩ := am_total w (ad_axis w av) x
  have xe := (am_cancel w na ax ae).mpr ((an_group w).single (ag_distrib w vv av av ax) cc)
  exact (ag_rows w am_refl am_refl xe).mp vv

/-- The exact threshold controls both coordinates at once.
    All trials at this gain use the very same counts and point. -/
theorem thermal_joint_gain (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (pa : ro_positive Q e o a) (px : ro_positive Q e o x)
    (atb : am_mul Q e o a T b) (bb : IntrinsicSum Q b b d)
    (rt : am_mul Q e o r T t) (xt : am_mul Q e o x t p)
    (ep : IntrinsicSum Q e p x) (kp : am_mul Q e o k p z)
    (aa : am_mul Q e o r A F) (fh : IntrinsicSum Q F H z)
    (ag : IntrinsicSum Q A G H) (pA : ro_positive Q e o A) (pg : ro_positive Q e o G) :
    ∀ m g I c, ro_positive Q e o m → am_mul Q e o m k g →
      IntrinsicSum Q e g I → am_mul Q e o I d c →
      ∃ h i j, am_mul Q e o m z h ∧ am_mul Q e o m A i ∧ am_mul Q e o m H j ∧
        ro_positive Q e o i ∧ ro_less Q e o i j ∧ ro_less Q e o j h ∧
        (ro_less Q e o h e ↔ ro_less Q e o c a) ∧
        (SameRow Q h e ↔ SameRow Q c a) ∧ (ro_less Q e o e h ↔ ro_less Q e o a c) := by
  intro m g I c pm mk eg ic
  obtain ⟨h,mz,_⟩ := am_total w (ad_axis w mk) z
  obtain ⟨i,ma,_⟩ := am_total w (ad_axis w mk) A
  obtain ⟨j,mh,_⟩ := am_total w (ad_axis w mk) H
  have pf := ro_times w (ro_rise w (ro_unit w).1 (ro_unit w) two) pA aa
  exact ⟨h,i,j,mz,ma,mh,ro_times w pm pA ma,(ro_dilate w pm ma mh).mp ⟨G,pg,ag⟩,
    (ro_dilate w pm mh mz).mp ⟨F,pf,an_swap w fh⟩,
    thermal_gain_exact w two pa px atb bb rt xt ep kp mk eg ic mz⟩

#print axioms thermal_count_half
#print axioms thermal_joint_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
