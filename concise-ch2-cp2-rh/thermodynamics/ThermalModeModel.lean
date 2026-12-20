import ThermalGeometry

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

/-- A closed case of the half shift and the change of both
    geometric coordinates on the same two tables. -/
theorem thermal_mode_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    ModeGeometry Q e o K L r s o e e o o o o e ∧
    ∃ a a' T S Y B Z Y' B' Z' x W p q A G E N i v R y z u l J F H,
      IntrinsicSum Q r r a ∧ IntrinsicSum Q a r a' ∧
      am_mul Q e o a T e ∧ am_mul Q e o a' S e ∧ ro_positive Q e o S ∧ ro_less Q e o S T ∧
      ModeReading Q e o K L a e Y B Z ∧ ModeReading Q e o K L a' e Y' B' Z' ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ModeGeometry Q e o K L r s S y z u l J F H ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o s x i ∧ am_mul Q e o a v r ∧
      IntrinsicSum Q v v e ∧ am_mul Q e o r T v ∧
      am_mul Q e o R Z' Z ∧ ShiftFit Q e o v E N R ∧ ShiftFit Q e o v x i R ∧
      ro_less Q e o J A ∧ ro_less Q e o H N := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_mode_geometry (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,two,three,_,zero,_,_,_,ex⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,zero,ex⟩

#print axioms thermal_mode_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
