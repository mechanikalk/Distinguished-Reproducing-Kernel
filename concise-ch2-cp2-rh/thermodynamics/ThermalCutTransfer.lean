import ThermalCutFactors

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

/-- In a single channel, commutation with a positive reference
    transfers positivity to every multiplier on the same strict
    side of one. This also works for reports in the full plane. -/
theorem thermal_cut_transfer (w : rw_marked Q e o f M D P)
    (pi : ro_positive Q e o I)
    (side : (ro_less Q e o e R ∧ ro_less Q e o e r) ∨
            (ro_less Q e o R e ∧ ro_less Q e o r e))
    (ri : am_mul Q e o R i j) (rk : am_mul Q e o r I k)
    (ij : IntrinsicSum Q I j t) (ik : IntrinsicSum Q i k t) :
    ro_positive Q e o i := by
  have ai := am_star_axis w (ro_self w pi.1)
  have scale := ro_dilate w pi (am_one_right w ai) (aq_comm w rk ai)
  obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total I i
  rcases side with ⟨⟨d,pd,ed⟩,er⟩|⟨⟨d,pd,rd⟩,re⟩
  · have lt := (thermal_translate w (an_swap w il) ik).mp (scale.mp er)
    have inc := (thermal_translate w il ij).mpr lt
    obtain ⟨m,dm,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) i
    have im := ad_right w (an_group w) ed am_one_left dm ri
    exact (thermal_sign_factor w pd dm).2 ((ro_pos_iff w).mpr
      ((thermal_translate w ((rc_add_zero w am_refl).mpr am_refl) im).mpr inc))
  have ki := (ro_dilate w pi (aq_comm w rk ai) (am_one_right w ai)).mp re
  have tl := (thermal_translate w ik (an_swap w il)).mp ki
  have dec := (thermal_translate w ij il).mpr tl
  obtain ⟨m,dm,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) i
  have jm := ad_right w (an_group w) rd ri dm am_one_left
  exact (thermal_sign_factor w pd dm).2 ((ro_pos_iff w).mpr
    ((thermal_translate w ((rc_add_zero w am_refl).mpr am_refl) jm).mpr dec))

#print axioms thermal_cut_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
