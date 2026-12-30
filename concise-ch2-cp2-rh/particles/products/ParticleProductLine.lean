import ParticleProductClass
import ParticleProductReverse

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

/-- Each factor admits some critical completion. The same two factors
    pass the pairing test together exactly when partner reversal
    preserves the product line, for any allowed reversal. -/
theorem particle_product_line (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (left : ∃ A', PairResolution Q e o F' A') (right : ∃ B', PairResolution Q e o G' B')
    (ph : PowerSpace Q e o K r H') (prod : SectionProduct Q e o F' G' H') :
    (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      (AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a) ∧
      (FrameZeros Q e o H' ↔ PairResolution Q e o F' G') ∧
      (PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (ResolvedLine Q e o K L H' ↔ (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') ∧
      (ResolvedLine Q e o K L H' ↔
        ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') ∧
      (∃ i, ap_value Q e o i i e ∧ H' i o) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∀ S', SectionSpan Q e o (fun _ => True) K S' → PartnerRead Q e o R' H' S' →
          (PairResolution Q e o F' G' ↔ ∃ a, SectionRatio Q e o H' S' a)) := by
  obtain ⟨_,fa⟩ := left
  obtain ⟨_,gb⟩ := right
  obtain ⟨u,i,ui,first,_⟩ := (particle_resolution_labels w kc lp).mp fa
  obtain ⟨v,_,vj,second,_⟩ := (particle_resolution_labels w kc lp).mp gb
  have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 ph.1 prod
  obtain ⟨live,add,frame,apart,alt,common⟩ :=
    particle_product_class w kc lp two three four ui.2.1 vj.2.1 first second ph prod
  have hi := (blank i).mpr (.inl ((first i o).mpr (ap_swap w ui.2.2.2 am_star_zero)))
  have root : ∃ x, ap_value Q e o x x e ∧ H' x o := ⟨i,ui.2.2.1,hi⟩
  refine ⟨live,add,frame,apart,alt,common,root,?_⟩
  intro R' rev cells S' ss partner
  have fix := (particle_product_reverse w kc lp two three four ph live rev cells ss partner).1
  exact frame.symm.trans (fix.trans ⟨fun h => h.2,fun scale => ⟨root,scale⟩⟩)

#print axioms particle_product_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
