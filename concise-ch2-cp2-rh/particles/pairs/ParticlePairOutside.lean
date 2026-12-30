import ParticlePairKeep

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

/-- The mixed section fixed by one reversal cannot even fit all
    its partners into two lines. -/
theorem particle_pair_outside (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      PartnerRead Q e o R' H' H' ∧ ¬ TwoPartnerLines Q e o K L H' := by
  obtain ⟨H',sh,live,self,no⟩ := particle_product_single w kc lp two three four rev cells
  refine ⟨H',sh,live,self,?_⟩
  intro cover
  obtain ⟨_,_,ph,_⟩ := particle_pair_order w kc lp two three four sh live cover
  apply no
  exact (particle_pair_keep w kc lp two three ph live rev cells sh self).mp
    ⟨e,fun _ _ _ hx hy => am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three sh hx hy)⟩

#print axioms particle_pair_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
