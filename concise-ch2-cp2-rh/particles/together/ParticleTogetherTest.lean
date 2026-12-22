import ParticleProbeReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Apply each of the two motions to both inputs. Test a gain
    on the sum, leaving its value free. -/
def CoupledTrace (Q : X → X → Prop) (e o : X) (R' S' : X → X → Prop)
    (Φ : X → X → X → Prop) (q : X) : Prop :=
  ∀ x y u v p l a b c d, R' x u → R' y v → S' x p → S' y l →
    Φ x y a → Φ u v b → Φ p l c → IntrinsicSum Q b c d → am_mul Q e o q a d

/-- Read a two-input graph after moving both inputs together. -/
def CouplingMove (T' : X → X → Prop) (Ψ Φ : X → X → X → Prop) : Prop :=
  ∀ x y u v, T' x u → T' y v → ∀ z, Ψ x y z ↔ Φ u v z

theorem particle_together_row (w : rw_marked Q e o f M D₀ P)
    (tr : CoupledTrace Q e o R' S' Φ q) (row : SameRow Q q u) :
    CoupledTrace Q e o R' S' Φ u :=
  fun _ _ _ _ _ _ _ _ _ _ xr yr xs ys c d h s =>
    am_move w (tr _ _ _ _ _ _ _ _ _ _ xr yr xs ys c d h s) row am_refl am_refl

#print axioms CoupledTrace
#print axioms CouplingMove
#print axioms particle_together_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
