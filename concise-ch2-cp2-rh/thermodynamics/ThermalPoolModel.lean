import ThermalPoolReturn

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

/-- A measured cut with a strict normalized entropy comparison on a
    closed solution. The construction of the model stays downstream. -/
theorem thermal_pool_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      ∃ r s Z U N G W u v i j p, IntrinsicSum Q e e r ∧ IntrinsicSum Q r r s ∧
        rc_count Q e o s ∧ ModeReading Q e o K L s e Z U N ∧
        MeasuredCut Q e o K L s e Z U G W o e e u v i j p ∧
        ro_positive Q e o u ∧ ro_positive Q e o v ∧
        ro_positive Q e o i ∧ ro_positive Q e o j ∧ PoolComparison Q e o u v i j := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_pool_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,origin,solution,part.2⟩

#print axioms thermal_pool_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
