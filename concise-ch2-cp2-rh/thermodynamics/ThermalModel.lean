import ThermalReturn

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

/-- The separate constructed model proves that the datum is inhabited.
    Only this last step imports the witness from polar_closed. -/
theorem thermal_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (y c d q t m j A B : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e A ∧ IntrinsicSum Q A e B ∧
      ¬ AmplitudeDecay Q e o K L A e ∧ AmplitudeDecay Q e o K L B e ∧
      ¬ ColdVanishes Q e o K o ∧ ColdVanishes Q e o K e ∧
      (∃ y q R S V, WeightedStep Q e o K L A e e y q R S V ∧
        ¬ ∃ b z, ro_positive Q e o b ∧ ro_positive Q e o z ∧ StepBalance Q e o q R S V b z) ∧
      (∃ y q R S V b z, WeightedStep Q e o K L B e e y q R S V ∧
        ro_positive Q e o b ∧ ro_positive Q e o z ∧ StepBalance Q e o q R S V b z ∧
        ∃ U H, ShellSum Q e o q R S A U ∧ ShellGap Q e o R S b z A H ∧
          ro_positive Q e o H ∧ IntrinsicSum Q U H z) ∧
      K o o e ∧ L o o e ∧ K e e d ∧ L y y d ∧ rball Q e o y ∧
      IntrinsicSum Q q t e ∧ SameRow Q t q ∧ SameRow Q c j ∧
      ro_positive Q e o j ∧ ro_less Q e o j d ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d m e ∧ am_mul Q e o m j q := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  exact ⟨X,Q,thermal_witness (polar_recover sol ee)⟩

#print axioms thermal_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
