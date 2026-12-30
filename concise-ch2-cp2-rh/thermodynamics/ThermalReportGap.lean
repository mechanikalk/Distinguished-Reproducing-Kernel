import ThermalFarTransfer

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

/-- The gap from the total is exactly RY−SB. It is strictly
    positive and smaller than RY, even at the identity step. -/
theorem thermal_report_gap (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nb : ¬ SameRow Q b o) (pz : ro_positive Q e o Z) (pb : ro_positive Q e o B)
    (zb : IntrinsicSum Q Z B Y)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (hit : TotalReport Q e o Y B R S I F) (af : IntrinsicSum Q A F I) :
    ∃ r s h, am_mul Q e o R Y r ∧ am_mul Q e o S B s ∧
      IntrinsicSum Q s h r ∧ IntrinsicSum Q A h Z ∧
      ro_positive Q e o h ∧ ro_less Q e o h r := by
  obtain ⟨⟨r,ry,ri⟩,⟨s,sb,sf⟩⟩ := hit
  obtain ⟨id,lt⟩ := thermal_step_order w k' l' nb step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rx,row,px,_,_,_,_,_,_,_,pa,ve,vc,_⟩ := step
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' row
  have ph := compact_positive w row.1
  have pc := ro_times w ph ph hh
  have sr : RadialLe Q e o S R := by
    rcases ro_cases w x with xo|nx
    · exact thermal_le_same w (id xo)
    exact thermal_weak (lt nx)
  have pv := (thermal_amplitude w k' rx.2.2.1).2 _ px
  have pp := rpow_positive w pv.1 pa
  have ps := ro_times w pp pc vc
  have pr := ro_times w pp (ro_times w ph pc hc) ve
  obtain ⟨t,rb,_⟩ := am_total w (ad_axis w ry) B
  have ar := am_star_axis w (ro_self w pb.1)
  have st := thermal_le_scale w pb.1 sr (aq_comm w sb ar) (aq_comm w rb ar)
  have tr := (ro_dilate w pr rb ry).mp ⟨Z,pz,an_swap w zb⟩
  obtain ⟨h,pg,sh⟩ := thermal_le_lt w st tr
  have hr : ro_less Q e o h r := ⟨s,ro_times w ps pb sb,an_swap w sh⟩
  obtain ⟨u,fz⟩ := (an_group w).reversible.toProbeSum.total F Z
  have ih := az_difference w ri (az_rotate w sf fz (an_swap w zb)) sh
  obtain ⟨v,ah⟩ := (an_group w).reversible.toProbeSum.total A h
  have vz := (an_group w).cancel (az_rotate w (an_swap w af) ah ih) fz am_refl
  exact ⟨r,s,h,ry,sb,sh,(ag_rows w am_refl am_refl vz).mp ah,pg,hr⟩

#print axioms thermal_report_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
