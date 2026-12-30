import ParticleSectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A linear operator on the compact column span which commutes
    with every common motion. Use a graph so that existence and
    uniqueness of outputs need no choice of representatives. -/
def SharedOperator (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  (∀ F', SectionSpan Q e o (fun _ => True) K F' → ∃ G', 𝓣 F' G') ∧
  (∀ F' G', 𝓣 F' G' → SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G') ∧
  (∀ F' G' H', 𝓣 F' G' → 𝓣 F' H' → Equivalent G' H') ∧
  (∀ F' G' H' J', 𝓣 F' G' → Equivalent F' H' → Equivalent G' J' → 𝓣 H' J') ∧
  (∀ a F' G', Aligned Q e a → 𝓣 F' G' → 𝓣 (SectionScale Q e o a F') (SectionScale Q e o a G')) ∧
  (∀ F' G' H' J', 𝓣 F' G' → 𝓣 H' J' → 𝓣 (SectionAdd Q F' H') (SectionAdd Q G' J')) ∧
  ∀ R' F' G' H' J', TableAction K R' → TableAction L R' → 𝓣 F' G' →
    SectionMove R' F' H' → SectionMove R' G' J' → 𝓣 H' J'

/-- A candidate graph obtained by weighting the actual ray
    coefficients of the input. No motion test occurs here. -/
def WeightedSections (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (I J N W : X) (F' G' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
    ∀ x z, G' x z → ∃ a b c d, RayLaw Q e o F' x a b c d ∧ Blend Q e o I J N W a b c d z

/-- Evaluate the image of an actual column at its own label and
    compare it with the original diagonal, retaining its unit. -/
def OperatorRead (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) (x Z : X) : Prop :=
  ∃ G' y z, 𝓣 (fun u v => K u x v) G' ∧ G' x y ∧ K x x z ∧ am_mul Q e o z Z y

theorem particle_weighted_read (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (weighted : WeightedSections Q e o K I J N W F' G')
    (law : RayLaw Q e o F' x a b c d) (hit : G' x z) :
    Blend Q e o I J N W a b c d z := by
  obtain ⟨_,_,_,_,other,read⟩ := weighted.2.2 x z hit
  exact particle_blend_move w read (particle_law_unique w kc two three weighted.1 other law)

#print axioms SharedOperator
#print axioms WeightedSections
#print axioms OperatorRead
#print axioms particle_weighted_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
