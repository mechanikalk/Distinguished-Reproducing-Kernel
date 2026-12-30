import ParticlePairKeep
import ParticlePairCompare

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

theorem particle_pair_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (cover : TwoPartnerLines Q e o K L H') :
    ∃ j l, SectionOrder Q e o K j ∧ PowerSpace Q e o K j H' ∧
      (∀ n, PowerSpace Q e o K n H' → SameRow Q n j) ∧
      rpow_at Q e o g j l ∧
      ((SameRow Q l e ∧ (SameRow Q j o ∨ SameRow Q j r)) ∨
        (SameRow Q l g ∧ (SameRow Q j e ∨ SameRow Q j t))) ∧
      ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∃ S', PowerSpace Q e o K j S' ∧ PartnerRead Q e o R' H' S' ∧
          (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
          ((∃ a, SectionRatio Q e o H' S' a) ↔ KeepsPartnerLine Q e o K L H') ∧
          ∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) →
            ∃ T' U' a b, PowerSpace Q e o K j T' ∧ PowerSpace Q e o K j U' ∧
              PartnerRead Q e o Z' H' T' ∧ PartnerRead Q e o Z' S' U' ∧
              NormAt Q e o a e ∧ am_mul Q e o a l b ∧
              SectionRatio Q e o S' T' a ∧ SectionRatio Q e o H' U' b ∧
              (∀ c, SectionRatio Q e o S' T' c → SameRow Q c a) ∧
              (∀ d, SectionRatio Q e o H' U' d → SameRow Q d b) := by
  obtain ⟨j,order,ph,unique⟩ := particle_pair_order w kc lp two three four sh live cover
  have sign := particle_partner_sign w kc two three neg order
  have choice : ∃ l, rpow_at Q e o g j l ∧
      ((SameRow Q l e ∧ (SameRow Q j o ∨ SameRow Q j r)) ∨
        (SameRow Q l g ∧ (SameRow Q j e ∨ SameRow Q j t))) := by
    rcases particle_partner_alternative w kc two three neg order with pos|odd
    · exact ⟨e,pos,.inl ⟨am_refl,sign.1.mp pos⟩⟩
    exact ⟨g,odd,.inr ⟨am_refl,sign.2.mp odd⟩⟩
  obtain ⟨l,pow,parity⟩ := choice
  refine ⟨j,l,order,ph,unique,pow,parity,?_⟩
  intro R' rev cells
  obtain ⟨S',ss,hs⟩ := particle_partner_span w kc lp rev sh
  have ps := particle_partner_preserve w kc lp two three rev cells order ph ss hs
  exact ⟨S',ps,hs,particle_partner_live w kc two three rev.1 ss hs live,
    particle_pair_keep w kc lp two three ph live rev cells ss hs,
    particle_pair_compare w kc lp two three ph live neg pow rev cells ps hs⟩

#print axioms particle_pair_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
