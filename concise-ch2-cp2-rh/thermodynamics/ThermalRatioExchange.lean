import ThermalContactFit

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

/-- Complementary doubled ratios at both ends exchange exactly
    the same positive difference. -/
theorem thermal_ratio_exchange (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (aa : IntrinsicSum Q a a i) (tt : IntrinsicSum Q T T j)
    (ij : IntrinsicSum Q i j e)
    (bb : IntrinsicSum Q b b k) (ss : IntrinsicSum Q S S l)
    (kl : IntrinsicSum Q k l e) (sh : IntrinsicSum Q S h T) :
    IntrinsicSum Q a h b := by
  obtain ⟨x,at'⟩ := (an_group w).reversible.toProbeSum.total a T
  obtain ⟨y,bs⟩ := (an_group w).reversible.toProbeSum.total b S
  have rx := thermal_twice w two (raq_medial w aa tt at' at' ij)
  have ry := thermal_twice w two (raq_medial w bb ss bs bs kl)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have xy := (am_cancel w pr.2 rx ry).mpr am_refl
  obtain ⟨z,ah⟩ := (an_group w).reversible.toProbeSum.total a h
  have zs := thermal_regroup w ah (an_swap w sh) at'
  have zb := (an_group w).cancel (an_swap w ((ag_rows w am_refl am_refl xy).mp zs))
    (an_swap w bs) am_refl
  exact (ag_rows w am_refl am_refl zb).mp ah

/-- Inversion of positive radii reverses their strict order. -/
theorem thermal_contact_order (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (mn : ro_less Q e o m n)
    (mt : am_mul Q e o m t e) (nv : am_mul Q e o n v e) :
    ro_less Q e o v t := by
  have pn := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pm) mn)
  have pt := inverse_positive w pm mt
  obtain ⟨z,tn,_⟩ := am_total w (ad_axis w (am_reverse w mt)) n
  have ez := (ro_dilate w pt (am_reverse w mt) tn).mp mn
  exact (ro_dilate w pn nv (aq_comm w tn (ad_axis w nv))).mpr ez

#print axioms thermal_ratio_exchange
#print axioms thermal_contact_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
