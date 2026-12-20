import ThermalSpreadReport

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

/-- Compare the same two measurements at different stages.
    No coefficients are specified in the trial. The difference
    between the two second products is already a measured step. -/
theorem thermal_spread_transfer (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (re : am_mul Q e o r E h) (hg : IntrinsicSum Q h G c)
    (ri : am_mul Q e o r I k) (kf : IntrinsicSum Q k F c)
    (gf : ro_less Q e o G F) :
    (∃ a b, ro_positive Q e o a ∧ IntrinsicSum Q I a E ∧
      IntrinsicSum Q a a b ∧ IntrinsicSum Q G b F) ∧
    ∀ n z, (∃ x y, am_mul Q e o n E x ∧ IntrinsicSum Q x G z ∧
        am_mul Q e o n I y ∧ IntrinsicSum Q y F z) ↔ SameRow Q n r ∧ SameRow Q z c := by
  obtain ⟨b,pb,gb⟩ := gf
  have kb := az_difference w (an_swap w kf) (an_swap w hg) gb
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨a,pa,ia⟩ := (ro_dilate w pr ri re).mpr ⟨b,pb,kb⟩
  obtain ⟨t,rt,_⟩ := am_total w (ad_axis w re) a
  have rb := am_move w rt am_refl am_refl ((an_group w).cancel (ag_distrib w ia ri rt re) kb am_refl)
  refine ⟨⟨a,b,pa,ia,(ri_double w two).mp rb,gb⟩,?_⟩
  intro n z
  constructor
  · rintro ⟨x,y,nx,xg,ny,yf⟩
    have yb := az_difference w (an_swap w yf) (an_swap w xg) gb
    obtain ⟨_,na,_⟩ := am_total w (ad_axis w nx) a
    have ra := am_star_axis w (ro_self w pa.1)
    have nr := (am_cancel w pa.2 (aq_comm w na ra) (aq_comm w rb ra)).mpr
      ((an_group w).cancel (ag_distrib w ia ny na nx) yb am_refl)
    have xh := am_congr w nx re nr am_refl
    exact ⟨nr,(an_group w).single ((ag_rows w xh am_refl am_refl).mp xg) hg⟩
  rintro ⟨nr,zc⟩
  exact ⟨h,k,am_move w re (am_rev nr) am_refl am_refl,(ag_rows w am_refl am_refl zc).mpr hg,
    am_move w ri (am_rev nr) am_refl am_refl,(ag_rows w am_refl am_refl zc).mpr kf⟩

#print axioms thermal_spread_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
