import ThermalWeights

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

/-- A closed common example of a positive split and the two
    measured readings at the first output. -/
theorem thermal_weight_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s Y B : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    (∃ h t d c j z H T E C J p q g, ShellRow Q e o K L o e e e e o ∧
      ShellRow Q e o K L e h t d c j ∧ ShellRow Q e o K L z H T E C J ∧
      am_mul Q e o h h H ∧ ro_less Q e o e h ∧ ro_less Q e o h H ∧
      ShellWeight Q e o K L Y B e e o h p ∧ ShellWeight Q e o K L Y B h d j H q ∧
      ShellWeight Q e o K L Y B e e o H g ∧ ro_positive Q e o p ∧ ro_positive Q e o q ∧
      ro_positive Q e o g ∧ IntrinsicSum Q p q g) ∧
    ∃ d c j A F y q R S V U W G N,
      WeightedStep Q e o K L o e e e q d c j ∧ StepLoss Q e o d c Y B A F ∧
      ro_positive Q e o A ∧ ro_positive Q e o F ∧
      (∃ q', WeightedStep Q e o K L s e e y q' R S V) ∧ StepLoss Q e o R S U W G N ∧
      ro_positive Q e o G ∧ ro_positive Q e o N := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_weights (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,r,s,_,_,_,_,_,_,Y,B,two,three,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,cut,_,both⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,Y,B,ee,origin,pair,two,three,cut,both⟩

#print axioms thermal_weight_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
