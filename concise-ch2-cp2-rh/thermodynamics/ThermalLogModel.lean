import ThermalLogarithm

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

/-- The same tables realize the zero origin and a nonzero mode
    with intervals at every count precision. -/
theorem thermal_log_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r s : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
    EntropyBand Q e o o e o o ∧
    ∃ T x W p q A G N, am_mul Q e o s T e ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o A ∧
      ∀ m, rc_count Q e o m →
        ∃ l u d v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l d u ∧
          am_mul Q e o m d v ∧ ro_less Q e o v e := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,part,_⟩ := (thermal_logarithm (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,_,two,three,_,zero,_,_,_,_,_,_,_,ex⟩ := part
  exact ⟨X,Q,e,o,K,L,r,s,ee,origin,pair,two,three,zero,ex⟩

#print axioms thermal_log_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
