import AbcFirstJump
import AbcFirstFixed
import AbcFirstCube
import AbcFirstExample

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The least input and its changes are forced through each cutoff.
    The two identifications keep eventual stabilization explicit. -/
def AbcFirstLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ k h, rc_count Q e o k → rc_count Q e o h →
    ∃ x, AbcFirstInput Q e o k h x ∧ AbcFirstPass Q e o k h x ∧
      ∀ y, AbcFirstInput Q e o k h y → SameRow Q x y) ∧
  (∀ k h x, rc_count Q e o x → (AbcFirstPass Q e o k h x ↔
    ∀ i n, Turn Q e o i → AbcColumnMotion Q e i x n →
      ∀ c, rc_count Q e o c → Within Q e o c h → AbcEarlyHeight Q e o k c →
        CongruentCount Q e o c e n)) ∧
  (∀ k h j x y, AbcFirstInput Q e o k h x → AbcFirstInput Q e o k j y →
    Within Q e o h j → CountDvd Q e o x y) ∧
  (∀ k h c x y, rc_count Q e o h → IntrinsicSum Q h e c →
    AbcFirstInput Q e o k h x → AbcFirstInput Q e o k c y → AbcFirstJump Q e o k c x y) ∧
  (∀ k, rc_count Q e o k → (AbcColumnUnit Q e o (AbcEarlyHeight Q e o k) ↔
    ∃ x u, rc_count Q e o x ∧ am_mul Q e o x x u ∧
      ∀ j, rc_count Q e o j → Within Q e o u j → AbcFirstInput Q e o k j x)) ∧
  AbcFirstBound Q e o ∧ AbcFirstAvailable Q e o ∧ AbcFirstCube Q e o ∧ AbcFirstCluster Q e o ∧
  (∀ E F k, rc_count Q e o E → rc_count Q e o F → rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
      ∀ c, AbcEarlyHeight Q e o k c →
        ∃ u, rc_count Q e o u ∧ Within Q e o c u ∧ AbcEarlyHeight Q e o j u ∧
          ¬ AbcFirstTrial Q e o E F j u) ∧
  (∀ E F H, rc_count Q e o E → rc_count Q e o F → rc_count Q e o H →
    ∃ j u, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o u ∧
      Smaller Q e o H u ∧ AbcEarlyHeight Q e o j u ∧ ¬ AbcFirstTrial Q e o E F j u) ∧
  (AbcUniform Q e o ↔ AbcFirstLocal Q e o)

theorem abc_first_laws (w : rw_marked Q e o f M D P) : AbcFirstLaws Q e o := by
  refine ⟨?_,fun _ _ _ => abc_first_motion w,fun _ _ _ _ _ => abc_first_mono w,
    fun _ _ _ _ _ => abc_first_jump w,fun _ => abc_first_fixed w,
    abc_first_scale w,abc_first_available w,abc_first_cube w,abc_first_cluster w,
    fun _ _ _ => abc_first_obstruction w,fun _ _ _ => abc_first_example w,abc_first_polynomial w⟩
  intro k h hk hh
  obtain ⟨x,first⟩ := abc_first_exists w hk hh
  exact ⟨x,first,(first.2.2 x first.1).mpr (cd_self w first.1),fun _ => abc_first_unique w first⟩

#print axioms AbcFirstLaws
#print axioms abc_first_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
