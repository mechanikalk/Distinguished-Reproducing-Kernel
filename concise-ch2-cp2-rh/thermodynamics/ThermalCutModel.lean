import ThermalCutReturn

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

/-- Nonvacuity of the three simultaneous comparisons on one pair
    of tables, including a realized unbounded report. -/
theorem thermal_cut_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s u G W : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    IntrinsicSum Q e u o ∧ am_mul Q e o s G u ∧ am_mul Q e o r W u ∧
    (∃ Z, ShellTotal Q e o K L s e G W Z) ∧
    (∀ Z, ¬ ShellTotal Q e o K L r e G W Z) ∧
    (∀ Z, ¬ ShellTotal Q e o K L r s G W Z) ∧
    ChannelCoverage Q e o K L r s (TotalReport Q e o W u) ∧
    ChannelComposition Q e o K L r s (TotalReport Q e o W u) ∧
    ChannelWindow Q e o K L r s G W (TotalReport Q e o W u) ∧
    (∀ m, ro_positive Q e o m →
      ∃ A, EmittedLoss Q e o K L r s (TotalReport Q e o W u) A ∧ ro_less Q e o m A) ∧
    ∃ d B C A h, K o o e ∧ K e e d ∧ ro_positive Q e o A ∧
      ShellLossAt Q e o K L r s (TotalReport Q e o W u) e B ∧
      ShellLossAt Q e o K L r s (TotalReport Q e o W u) d C ∧
      IntrinsicSum Q B A h ∧ ro_less Q e o h C := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_cut_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,u,G,W,two,three,eu,sg,rw,_,example'⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,u,G,W,ee,origin,solution,two,three,eu,sg,rw,example'⟩

#print axioms thermal_cut_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
