import HRReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {U V H G Y Z J R₀ R₁ : X}
variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- The two coefficients of the shift step. In the second row
    (z + ε)(u + ε U) contributes z U + u at first order. -/
def HVStep (Q : X → X → Prop) (e o z n u h U H y j Y J : X) : Prop :=
  NormStep Q e o z n u h y j ∧
    ∃ a, IntrinsicSum Q H u a ∧ NormStep Q e o z n U a Y J

/-- Both columns start at the original unit inputs and both changes
    start blank. Use the same prime and its measured norm in all four. -/
def HVWalk (Q : X → X → Prop) (e o i z q u h v g U H V G : X) : Prop :=
  ∀ R : X → X → X → X → X → X → X → X → X → Prop, R e e o o e o o o o →
    (∀ a u h v g U H V G p b n x j y k X₁ J Y T,
      R a u h v g U H V G → PrimeEquation Q e o i p →
      am_mul Q e o p a b → NormAt Q e o p n →
      HVStep Q e o z n u h U H x j X₁ J → HVStep Q e o z n v g V G y k Y T →
      R b x j y k X₁ J Y T) →
    R q u h v g U H V G

def HVCoefficient (Q : X → X → Prop) (e o i z q c t : X) : Prop :=
  ∃ u h v g U H V G, HVWalk Q e o i z q u h v g U H V G ∧
    IntrinsicSum Q u g c ∧ IntrinsicSum Q U G t

theorem hv_axes (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rU : Aligned Q e U) (rH : Aligned Q e H)
    (step : HVStep Q e o z n u h U H y j Y J) :
    Aligned Q e y ∧ Aligned Q e j ∧ Aligned Q e Y ∧ Aligned Q e J := by
  obtain ⟨base,_,plus,next⟩ := step
  obtain ⟨ry,rj⟩ := norm_step_axes w ru rh base
  exact ⟨ry,rj,norm_step_axes w rU (an_sum_axis w rH ru plus) next⟩

#print axioms HVStep
#print axioms HVWalk
#print axioms HVCoefficient
#print axioms hv_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
