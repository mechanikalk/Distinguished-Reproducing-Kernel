import ThermalShellStepCounts
import ThermalMassCounts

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

/-- No nonnegative difference of two counts lies strictly between
    the blank and the unit. This applies to either reading. -/
theorem thermal_census_gap (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ae : ro_less Q e o a e)
    (xa : IntrinsicSum Q x a y) (cx : rc_count Q e o x) (cy : rc_count Q e o y) :
    False := by
  obtain ⟨u,cu,_,xu⟩ := (roc_gap w cx cy).mp ⟨a,pa,xa⟩
  exact thermal_subunit_noncount w pa ae (count_move w cu ((an_group w).cancel xu xa am_refl))

/-- The two shifts are obtained by dividing the same unit using the
    two coefficients of the raw shell equations. -/
theorem thermal_census_shifts (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) :
    ∃ a b, ro_positive Q e o a ∧ ro_positive Q e o b ∧
      ro_less Q e o b a ∧ ro_less Q e o a e ∧ am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
      (∀ t, am_mul Q e o r t e ↔ SameRow Q t a) ∧
      (∀ t, am_mul Q e o s t a ↔ SameRow Q t b) := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨a,pa,ra,first⟩ := thermal_divide w pr (ro_unit w)
  obtain ⟨b,pb,sb,last⟩ := thermal_divide w ps pa
  have er := roc_next w two
  have es := ro_trans w er (roc_next w three)
  have ae := (ro_dilate w pa (am_one_right w (am_star_axis w (ro_self w pa.1)))
    (aq_comm w ra (am_star_axis w (ro_self w pa.1)))).mp er
  have ba := (ro_dilate w pb (am_one_right w (am_star_axis w (ro_self w pb.1)))
    (aq_comm w sb (am_star_axis w (ro_self w pb.1)))).mp es
  exact ⟨a,b,pa,pb,ba,ae,ra,sb,first,last⟩

#print axioms thermal_census_gap
#print axioms thermal_census_shifts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
