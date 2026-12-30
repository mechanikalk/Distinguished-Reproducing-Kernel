import ThermalOutputTotal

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

/-- A closed example of the emitted total at counts (3,1). -/
theorem thermal_output_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    ∃ Y B Z G W, ModeReading Q e o K L s e Y B Z ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      IntrinsicSum Q Z B Y ∧ ro_positive Q e o Z ∧
      ChannelCoverage Q e o K L s e (TotalReport Q e o Y B) ∧
      ChannelComposition Q e o K L s e (TotalReport Q e o Y B) ∧
      ChannelWindow Q e o K L s e G W (TotalReport Q e o Y B) ∧
      ((∀ A, EmittedLoss Q e o K L s e (TotalReport Q e o Y B) A → ro_less Q e o A Z) ∧
      (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L s e (TotalReport Q e o Y B) A ∧
        IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
      ∀ c, (∀ A, EmittedLoss Q e o K L s e (TotalReport Q e o Y B) A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c) ∧
      ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L s e T →
        ChannelComposition Q e o K L s e T → ChannelWindow Q e o K L s e G W T →
        (∀ A, EmittedLoss Q e o K L s e T A → ro_less Q e o A Z) ∧
        (∀ h, ro_positive Q e o h → ∃ A d, EmittedLoss Q e o K L s e T A ∧
          IntrinsicSum Q A d Z ∧ ro_positive Q e o d ∧ ro_less Q e o d h) ∧
        ∀ c, (∀ A, EmittedLoss Q e o K L s e T A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_output_total (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,two,three,_,ex⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,ex⟩

#print axioms thermal_output_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
