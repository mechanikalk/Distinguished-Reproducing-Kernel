import ThermalAccumulation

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

/-- A closed instance of the measured example, through the very
    same theorem that operates on every solution. -/
theorem thermal_unit_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    ∃ n s l Y B Z g t, IntrinsicSum Q e e n ∧ IntrinsicSum Q n e s ∧
      IntrinsicSum Q s n l ∧ ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
      IntrinsicSum Q Z B Y ∧ am_mul Q e o s Y n ∧ am_mul Q e o l B n ∧
      am_mul Q e o s l g ∧ am_mul Q e o n n t ∧ am_mul Q e o g Z t ∧
      (∃ y q R S V, WeightedStep Q e o K L s e e y q R S V ∧ ¬ SameRow Q V o) ∧
      (∀ x y q R S V, WeightedStep Q e o K L s e x y q R S V →
        WidthMatch Q e o s l n Y B R S V) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨_,_,exampleAtUnit,_⟩,_⟩ :=
    (thermal_accumulation (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,origin,pair,exampleAtUnit⟩

#print axioms thermal_unit_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
