import ThermalRepetition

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

/-- An unconditional witness exhibiting both count ratios,
    both channel pairs and the strict comparison. -/
theorem thermal_repetition_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    ∃ d T Y B Z x W E N U S y b z X₁ X₂ A C V, IntrinsicSum Q s e d ∧
      am_mul Q e o s T e ∧ am_mul Q e o d S e ∧
      ModeReading Q e o K L s e Y B Z ∧ ModeReading Q e o K L d e y b z ∧
      ChannelPair Q e o r s T Y B x W U ∧ ChannelPair Q e o r s S y b X₁ X₂ V ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o x W N ∧ am_mul Q e o T E U ∧
      IntrinsicSum Q X₁ X₂ A ∧ am_mul Q e o X₁ X₂ C ∧ am_mul Q e o S A V ∧
      ro_positive Q e o S ∧ ro_positive Q e o V ∧
      ro_less Q e o S T ∧ ro_less Q e o V U := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_repetition (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,two,three,_,_,both⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,both⟩

#print axioms thermal_repetition_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
