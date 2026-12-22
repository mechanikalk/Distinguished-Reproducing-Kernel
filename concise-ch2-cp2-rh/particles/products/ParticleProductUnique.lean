import ParticleProductMake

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

/-- Pointwise multiplication gives exactly one output graph inside
    the entire compact span, even before individual calibration. -/
theorem particle_product_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G') :
    ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
      ∀ S', SectionSpan Q e o (fun _ => True) K S' → SectionProduct Q e o F' G' S' →
        ∀ x a, H' x a ↔ S' x a := by
  obtain ⟨H',ph,prod⟩ := particle_product_make w kc two three pf pg
  refine ⟨H',ph,prod,?_⟩
  intro S' ss other x a
  obtain ⟨b,fx⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨c,gx⟩ := (particle_span w kc two three pg.1 x).1
  constructor
  · intro ha
    obtain ⟨d,sd⟩ := (particle_span w kc two three ss x).1
    exact particle_section_rows w kc ss sd
      (am_congr w (other x b c d fx gx sd) (prod x b c a fx gx ha) am_refl am_refl)
  intro sa
  obtain ⟨d,hd⟩ := (particle_span w kc two three ph.1 x).1
  exact particle_section_rows w kc ph.1 hd
    (am_congr w (prod x b c d fx gx hd) (other x b c a fx gx sa) am_refl am_refl)

#print axioms particle_product_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
