import ParticleProductAdditive
import ParticleProductFrame
import ParticleProductCommon
import ParticleProductMotion
import ParticleProductSplit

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

/-- The two factors can be tested before or after multiplication.
    The common direction is recovered even if the product originally
    reported its scalar responses at a different direction. -/
theorem particle_product_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ph : PowerSpace Q e o K r H') (prod : SectionProduct Q e o F' G' H') :
    (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      (AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a) ∧
      (FrameZeros Q e o H' ↔ PairResolution Q e o F' G') ∧
      (PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (ResolvedLine Q e o K L H' ↔ (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') ∧
      (ResolvedLine Q e o K L H' ↔
        ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') := by
  have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 ph.1 prod
  have live := particle_product_live w uu vv first second blank
    (fun x => (particle_span w kc two three ph.1 x).1)
    (fun _ _ hx => particle_section_rows w kc ph.1 hx)
  have add := particle_product_additive w uu vv first second blank
  have frame := particle_product_frame w kc lp uu vv first second blank
  have apart : PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a := by
    rintro pair ⟨a,ratio⟩
    have vu := ap_swap w ((particle_product_pair w kc lp uu vv first second).mp pair) am_star_zero
    exact am_one_live w ((am_zero w (ratio v o e ((first v o).mpr vu)
      ((second v e).mpr vv))).mpr (.inr am_refl))
  have forward : ResolvedLine Q e o K L H' →
      (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G' := by
    intro hit
    rcases particle_product_split w kc lp two three four ph hit with ha|hf
    · exact .inl (add.mp ha)
    exact .inr (frame.mp hf)
  have back := particle_product_common (L:=L) w kc two three uu vv first second ph prod
  have lift := particle_product_motion w kc lp uu vv first second
  exact ⟨live,add,frame,apart,⟨forward,fun alt => back ⟨u,uu,lift alt⟩⟩,
    ⟨fun hit => ⟨u,uu,lift (forward hit)⟩,back⟩⟩

#print axioms particle_product_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
