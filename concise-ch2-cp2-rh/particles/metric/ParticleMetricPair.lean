import ParticleMetricColumn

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Evaluate a linear combination of the measured quadratic columns
    against the conjugate readings of a second section. Quantification
    over relations expresses the least closure under the section laws. -/
def ColumnPair (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (r : X)
    (H' I' : X → X → Prop) (a : X) : Prop :=
  ∀ P : (X → X → Prop) → X → Prop,
    (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → P C' c) →
    (∀ F' s b c, P F' b → am_mul Q e o s b c → P (SectionScale Q e o s F') c) →
    (∀ F' G' b c d, P F' b → P G' c → IntrinsicSum Q b c d → P (SectionAdd Q F' G') d) →
    (∀ F' G' b c, P F' b → Equivalent F' G' → SameRow Q b c → P G' c) →
    P H' a

theorem particle_metric_base (col : QuadraticColumn Q e o K r y H') (hit : I' y b)
    (star : am_star Q e o b a) : ColumnPair Q e o K r H' I' a :=
  fun _ read _ _ _ => read _ _ _ _ col hit star

theorem particle_metric_scale (val : ColumnPair Q e o K r H' I' a) (mul : am_mul Q e o s a b) :
    ColumnPair Q e o K r (SectionScale Q e o s H') I' b :=
  fun P read scale add eq => scale _ _ _ _ (val P read scale add eq) mul

theorem particle_metric_add (left : ColumnPair Q e o K r F' I' a)
    (right : ColumnPair Q e o K r G' I' b) (sum : IntrinsicSum Q a b c) :
    ColumnPair Q e o K r (SectionAdd Q F' G') I' c :=
  fun P read scale add eq => add _ _ _ _ _ (left P read scale add eq) (right P read scale add eq) sum

theorem particle_metric_move (val : ColumnPair Q e o K r H' I' a)
    (equiv : Equivalent H' G') (same : SameRow Q a b) : ColumnPair Q e o K r G' I' b :=
  fun P read scale add eq => eq _ _ _ _ (val P read scale add eq) equiv same

#print axioms ColumnPair
#print axioms particle_metric_base
#print axioms particle_metric_scale
#print axioms particle_metric_add
#print axioms particle_metric_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
