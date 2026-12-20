import ThermalIntervalReweighting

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

/-- A closed strict interval between two actual nonidentity
    readings. No model is used to derive the general result. -/
theorem thermal_interval_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    ∃ Z U N G W y q R S V, ModeReading Q e o K L s e Z U N ∧
      (∃ g, IntrinsicSum Q e g o ∧ am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      WeightedStep Q e o K L s e e y q R S V ∧
      ∃ H T E C J p v A F Y B X₁ X₂,
        ShellRow Q e o K L y H T E C J ∧ Amplitude Q e o K e o p ∧
        rpow_at Q e o p s v ∧ ro_positive Q e o v ∧
        am_mul Q e o v E R ∧ am_mul Q e o v C S ∧ am_mul Q e o v J V ∧
        StepLoss Q e o E C G W A F ∧ StepLoss Q e o R S Z U Y B ∧
        am_mul Q e o v A X₁ ∧ am_mul Q e o v F X₂ ∧
        ro_less Q e o X₁ Y ∧ ro_less Q e o Y A ∧ ro_less Q e o X₂ B ∧ ro_less Q e o B F ∧
        ∃ z' i' j' r' s' t' d c g H₀ T₀ E₀ C₀ J₀ H₁ T₁ E₁ C₁ J₁ p₀ p₁ v₀ v₁
          a₀ b₀ a₁ b₁ f₀ g₀ f₁ g₁ m h l u,
          K e e d ∧ K e e c ∧ K z' z' g ∧ am_mul Q e o d c g ∧
          WeightedStep Q e o K L s e z' i' j' r' s' t' ∧
          ShellRow Q e o K L y H₀ T₀ E₀ C₀ J₀ ∧ ShellRow Q e o K L i' H₁ T₁ E₁ C₁ J₁ ∧
          am_mul Q e o H₀ H H₁ ∧ Amplitude Q e o K e o p₀ ∧ Amplitude Q e o K z' o p₁ ∧
          rpow_at Q e o p₀ s v₀ ∧ rpow_at Q e o p₁ s v₁ ∧ am_mul Q e o v₀ v v₁ ∧
          StepLoss Q e o R S Z U a₀ b₀ ∧ StepLoss Q e o r' s' Z U a₁ b₁ ∧
          StepLoss Q e o E₀ C₀ G W f₀ g₀ ∧ StepLoss Q e o E₁ C₁ G W f₁ g₁ ∧
          ShellWeight Q e o K L G W H₀ E₀ J₀ H₁ m ∧
          IntrinsicSum Q f₀ m f₁ ∧ IntrinsicSum Q a₀ h a₁ ∧
          am_mul Q e o v₁ m l ∧ am_mul Q e o v₀ m u ∧
          ro_less Q e o l h ∧ ro_less Q e o h u := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_interval_reweighting (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,two,three,_,ex⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,ex⟩

#print axioms thermal_interval_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
