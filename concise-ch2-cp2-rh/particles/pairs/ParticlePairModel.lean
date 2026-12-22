import ParticlePairReturn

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

theorem particle_pair_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H g : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧ IntrinsicSum Q e g o ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      ((∀ j, SectionOrder Q e o K j → ∃ b,
          (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
          (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
          ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
        ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
          ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        (TwoPartnerLines Q e o K L H' ↔ OnePartnerLine Q e o K L H') ∧
        (OnePartnerLine Q e o K L H' ↔ ∃ j, PowerSpace Q e o K j H') ∧
        (OnePartnerLine Q e o K L H' ↔ ∃ b, OperatorGain Q e o 𝓣 b H') ∧
        (OnePartnerLine Q e o K L H' ↔ ∃ 𝒮, SharedAtom Q e o K L 𝒮 ∧ 𝒮 H') ∧
        (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 H' →
          (∀ 𝒯, SharedAtom Q e o K L 𝒯 → 𝒯 H' → ∀ F', 𝒮 F' ↔ 𝒯 F') ∧
          ∃ j m c, PowerSpace Q e o K j H' ∧ IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
            ∀ a b, SectorCensus Q e o 𝒮 a b ↔ SameRow Q a m ∧ SameRow Q b c)) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        TwoPartnerLines Q e o K L H' →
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
                (∀ d, SectionRatio Q e o H' U' d → SameRow Q d b)) ∧
      (∀ j, SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ j, SectionOrder Q e o K j → ((¬ SameRow Q j o) ↔
        ∃ H', PowerSpace Q e o K j H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
          OnePartnerLine Q e o K L H' ∧ ¬ KeepsPartnerLine Q e o K L H')) ∧
      (∃ H', PowerSpace Q e o K r H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        OnePartnerLine Q e o K L H' ∧ ¬ KeepsPartnerLine Q e o K L H' ∧ ¬ ResolvedLine Q e o K L H') ∧
      ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        PartnerRead Q e o R' H' H' ∧ ¬ TwoPartnerLines Q e o K L H' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_pair_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,g,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,g,𝓣,ee,origin,solution,found⟩

#print axioms particle_pair_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
