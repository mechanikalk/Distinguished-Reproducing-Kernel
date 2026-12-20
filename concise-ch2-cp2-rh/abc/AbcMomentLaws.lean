import AbcBucketLaws
import AbcFullCount
import AbcDegreeRatio
import AbcCeilingObstruction
import AbcCapacityLaws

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

/-- The degree in the constructed estimate still grows with k.
    Any one positive degree working for the original observations at
    all exponents would be equivalent to the target. -/
def AbcMomentLaws (Q : X → X → Prop) (e o : X) : Prop :=
  AbcBucketLaws Q e o ∧ AbcCapacityLaws Q e o ∧ AbcAllCeilings Q e o ∧ AbcFullCount Q e o ∧
  AbcCeilingObstruction Q e o ∧ (AbcUniform Q e o ↔ AbcDegreeRatio Q e o) ∧
  ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → (AbcUniform Q e o ↔ AbcDegree Q e o d)

theorem abc_moment_laws (w : rw_marked Q e o f M D P) : AbcMomentLaws Q e o := by
  have mass := (abc_mass_laws w).2.2.1.mp
  refine ⟨abc_bucket_laws w,abc_capacity_laws w,abc_all_ceilings w,abc_full_count w,abc_ceiling_obstruction_laws w,
    ⟨fun all => abc_degree_ratio w (abc_mass_degree w (count_one w) (am_one_live w) (mass all)),
      fun ratio => abc_tail_uniform w (abc_ratio_tail w ratio)⟩,?_⟩
  intro d hd nd
  exact ⟨fun all => abc_mass_degree w hd nd (mass all),
    fun bound => abc_tail_uniform w (abc_degree_tail w hd nd bound)⟩

#print axioms AbcMomentLaws
#print axioms abc_moment_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
