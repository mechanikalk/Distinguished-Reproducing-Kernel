import ThermalRadialOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A strict precision test can be read on the two factors of
    the inverse identity. No cofinality or choice of grid enters. -/
theorem thermal_excess_gain (w : rw_marked Q e o f M D₀ P)
    (pl : ro_positive Q e o l) (lx : am_mul Q e o l x g) :
    ∀ a, ro_positive Q e o a →
      ∃ b v, am_mul Q e o a g b ∧ am_mul Q e o a x v ∧
        (ro_less Q e o v e ↔ ro_less Q e o b l) := by
  intro a pa
  have ra := am_star_axis w (ro_self w pa.1)
  obtain ⟨b,ag,_⟩ := am_total w ra g
  obtain ⟨v,ax,_⟩ := am_total w ra x
  exact ⟨b,v,ag,ax,ro_dilate w pl (raq_cross w ax lx ag) (am_one_right w (ad_axis w lx))⟩

/-- Six is larger than four. One and the same scale test will
    therefore control the energy gap and the cold measurement. -/
theorem thermal_excess_units (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g) :
    rc_count Q e o g ∧ ro_positive Q e o g ∧ ro_less Q e o e g ∧ ro_less Q e o c g := by
  have cr := rc_succ (count_one w) two
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ec := (ro_dilate w pr (am_one_right w (ad_axis w four)) four).mp (roc_next w two)
  have cg := (ro_dilate w pr four (aq_comm w six (ad_axis w four))).mp (roc_next w three)
  exact ⟨count_mul w (rc_succ cr three) cr six,
    ro_times w (ro_rise w pr.1 (ro_unit w) three) pr six,
    ro_trans w (roc_next w two) (ro_trans w ec cg),cg⟩

#print axioms thermal_excess_gain
#print axioms thermal_excess_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
