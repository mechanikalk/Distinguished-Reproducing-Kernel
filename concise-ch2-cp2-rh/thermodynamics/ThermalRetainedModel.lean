import ThermalRetainedEvaluation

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

/-- The two full evaluations at the blank in a constructed model. -/
theorem thermal_retained_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    TableAction K (SameRow Q) ∧ TableAction L (SameRow Q) ∧
    let U' := RetainedRows Q e o K L (SameRow Q o)
    let V' := RetainedRows Q e o K L U'
    K o o e ∧ RadiusPeak Q e o U' e e ∧
    ∃ d s h c, K e e d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e e h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      am_mul Q e o d d s ∧ ro_less Q e o e s ∧ RadiusPeak Q e o V' d s ∧
      ∀ z, U' z → ¬ SameRow Q d z := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_retained_evaluation (polar_recover sol ee)).2 e ee
  obtain ⟨_,first,second,_,_,_,_,_,example'⟩ := part
  exact ⟨X,Q,e,o,K,L,ee,origin,pair,first,second,example'⟩

#print axioms thermal_retained_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
