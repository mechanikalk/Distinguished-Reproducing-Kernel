import ThermalFactorSelection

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

/-- A closed realization with two different factors at (3,1).
    The field witness enters only here. -/
theorem thermal_factor_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    ∃ T Y B Z x W p q A G N E U u v y₁ b₁ z₁ y₂ b₂ z₂ R S,
      am_mul Q e o s T e ∧ ro_positive Q e o T ∧
      ModeReading Q e o K L s e Y B Z ∧ ro_positive Q e o Z ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_less Q e o W x ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o T E U ∧
      IntrinsicSum Q s s u ∧ IntrinsicSum Q s u v ∧
      ModeReading Q e o K L u e y₁ b₁ z₁ ∧ ModeReading Q e o K L v e y₂ b₂ z₂ ∧
      ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
      am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
      ShellProduct Q e o (fun i => SameRow Q i x ∨ SameRow Q i W) r R S ∧
      ∀ allow n, ShellProduct Q e o allow n R S ↔ SameRow Q n r ∧
        (∃ i, allow i ∧ SameRow Q i x) ∧ (∃ j, allow j ∧ SameRow Q j W) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_factor_selection (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,two,three,_,ex⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,ex⟩

#print axioms thermal_factor_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
