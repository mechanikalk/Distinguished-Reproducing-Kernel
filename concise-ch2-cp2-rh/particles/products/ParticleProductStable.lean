import ParticleProductTwo
import ParticleProductSingle
import ParticleProductWitness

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

/-- Among all live sections, exactly two orbits keep their lines
    under every admissible reversal. Neither an order nor a scalar
    response to a stabilizer is supplied. -/
theorem particle_product_stable (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pc : PowerSpace Q e o K o C') (lc : ∃ x z, C' x z ∧ ¬ SameRow Q z o)
    (pb : PowerSpace Q e o K r B') (rb : ResolvedLine Q e o K L B')
    (zb : FrameZeros Q e o B') :
    (¬ SharedRay Q e o K L C' B') ∧
      ∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        (KeepsPartnerLine Q e o K L H' ↔ SharedRay Q e o K L C' H' ∨ SharedRay Q e o K L B' H') := by
  constructor
  · intro move
    have other := particle_orbit_power w kc lp two three pc pb.1 move
    obtain ⟨x,z,bx,nz⟩ := rb.2.1
    exact ri_two_live w two (particle_order_separate w kc two three pb other bx nz)
  intro H' sh live
  constructor
  · intro keep
    rcases particle_product_even w kc lp two three four sh live keep with ph|⟨ph,frame⟩
    · obtain ⟨_,ratio⟩ := particle_product_flat w kc two three pc lc ph
      exact .inl (particle_orbit_ratio w kc lp two three pc.1 sh live ratio)
    have hit := (particle_product_selection w kc lp two three four ph live).2.2.2.1 frame
    exact .inr ((particle_orbit_class w kc lp two three four rb hit).mpr
      ⟨⟨r,pb,ph⟩,fun _ => frame,fun _ => zb⟩)
  intro either
  apply particle_product_suffices w kc lp two three four sh live
  rcases either with ch|bh
  · exact .inl (particle_orbit_power w kc lp two three pc sh ch)
  exact .inr ⟨particle_orbit_power w kc lp two three pb sh bh,
    (particle_orbit_zeros w kc lp two three pb.1 sh bh).mp zb⟩

#print axioms particle_product_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
