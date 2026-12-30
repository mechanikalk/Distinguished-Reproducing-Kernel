import ThermalContactCell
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

/-- Vary the perpendicular coordinate while keeping the same unit pairing. -/
theorem thermal_contact_offset (w : rw_marked Q e o f M D P) (ee : Q e e)
    (du : am_mul Q e o d u e) (au : am_star Q e o u u) (uu : am_mul Q e o u u p)
    (ab : am_star Q e o b b) (bb : am_mul Q e o b b g) (pg : IntrinsicSum Q p g t) :
    ∃ z, Q d z ∧ ap_value Q e o z z t ∧ ap_value Q e o z f b := by
  obtain ⟨x,bx,_⟩ := am_total w (ad_axis w bb) f
  obtain ⟨z,ax⟩ := (an_group w).reversible.toProbeSum.total u x
  obtain ⟨ze,zf⟩ := ap_coordinates w ax bx (ad_axis w uu)
  have dz := ap_linear w (ap_swap w ze au) (am_one_right w (ad_axis w du)) du
  exact ⟨z,(thermal_contact_one w ee).mpr dz,ap_formula w ax bx ax bx au ab uu bb pg,zf⟩

/-- Beyond the contact radius, opposite perpendicular coordinates give
    two distinguishable points in contact with the very same row. -/
theorem thermal_contact_split (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e r) (du : am_mul Q e o d u e)
    (au : am_star Q e o u u) (uu : am_mul Q e o u u p) (pt : ro_less Q e o p t) :
    ∃ y z, Q d y ∧ Q d z ∧ ap_value Q e o y y t ∧ ap_value Q e o z z t ∧
      ¬ SameRow Q y z := by
  obtain ⟨g,⟨⟨b,ab,bb⟩,ng⟩,pg⟩ := pt
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b o
  have neg : hs_sign Q o false b c := bc
  have ac := hs_sign_star w ab neg neg
  have cc := signed_product_cancel w (ad_axis w bb) (ad_axis w bb) bb neg neg
  obtain ⟨y,dy,yy,yf⟩ := thermal_contact_offset w ee du au uu ab bb pg
  obtain ⟨z,dz,zz,zf⟩ := thermal_contact_offset w ee du au uu ac cc pg
  refine ⟨y,z,dy,dz,yy,zz,?_⟩
  intro yz
  have eq := ap_unique w (ap_compat w yf yz am_refl am_refl) zf
  have bo := thermal_twice w two ((ag_rows w am_refl (am_rev eq) am_refl).mp bc)
  rcases (am_zero w bo).mp am_refl with zero|zero
  · exact (ro_rise w (ro_unit w).1 (ro_unit w) two).2 zero
  exact ng ((am_zero w bb).mpr (.inl zero))

#print axioms thermal_contact_offset
#print axioms thermal_contact_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
