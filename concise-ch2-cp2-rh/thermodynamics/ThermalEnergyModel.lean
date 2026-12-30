import ThermalEnergyLaws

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

/-- A closed instance with both a positive energy change and
    disjoint readings, including the raw interval on the same pair. -/
theorem thermal_energy_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    ModeGeometry Q e o K L r s o e e o o o o e ∧
    ∃ c T S x W p q A G N y z i j B H R, IntrinsicSum Q s e c ∧
      am_mul Q e o s T e ∧ am_mul Q e o c S e ∧ ro_positive Q e o S ∧ ro_less Q e o S T ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ModeGeometry Q e o K L r s S y z i j B H R ∧
      (∃ a b l u g, RadialBand Q e o N a b ∧ am_mul Q e o o a l ∧ SameRow Q l o ∧
        am_mul Q e o T b u ∧ am_mul Q e o T A g ∧ ro_positive Q e o g ∧
        ∀ z c, EndpointTrial Q e o T o l u z c g ↔ SameRow Q z A ∧ SameRow Q c e) ∧
      (∃ a b l u, EntropyBand Q e o B R a b ∧ EntropyBand Q e o A N l u ∧ ro_less Q e o b l) ∧
      ∃ h d U V g F a b l u J Z Y X₁ X₂,
        IntrinsicSum Q S h T ∧ IntrinsicSum Q B d A ∧ am_mul Q e o T A U ∧
        am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
        am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
        (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
        IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
        EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_energy_laws (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,two,three,_,zero,_,_,_,ex⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,zero,ex⟩

#print axioms thermal_energy_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
