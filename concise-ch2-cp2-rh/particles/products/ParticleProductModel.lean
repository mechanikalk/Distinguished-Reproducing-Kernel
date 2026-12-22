import ParticleProductReturn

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

theorem particle_product_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ F', OperatorGain Q e o 𝓣 H F' ↔ PowerSpace Q e o K e F') ∧
      (∀ F', OperatorGain Q e o 𝓣 o F' ↔ PowerSpace Q e o K r F') ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        (∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        PartnerRead Q e o R' H' H' ∧ ¬ KeepsPartnerLine Q e o K L H') ∧
        ∀ i, Turn Q e o i →
          ∃ Z', ReverseReading K L Z' ∧ (∀ x y, Z' x y → K x y e ∧ L x y e) ∧
          (∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y) ∧
          ∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
            (KeepsPartnerLine Q e o K L H' ↔
              (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
                PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a) ∧
              (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
                PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a))) ∧
      (∃ C' F' G' B', PowerSpace Q e o K o C' ∧ (∀ x, C' x e) ∧ PairResolution Q e o F' G' ∧
        PowerSpace Q e o K r B' ∧ SectionProduct Q e o F' G' B' ∧
        (∃ x z, B' x z ∧ ¬ SameRow Q z o) ∧ FrameZeros Q e o B' ∧
        (¬ SharedRay Q e o K L C' B') ∧
        ∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
          (KeepsPartnerLine Q e o K L H' ↔ SharedRay Q e o K L C' H' ∨ SharedRay Q e o K L B' H')) ∧
      (∀ H', OperatorGain Q e o 𝓣 o H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        (∃ u, ap_value Q e o u u e ∧ H' u o) ∧
        (FrameZeros Q e o H' ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
          SectionProduct Q e o F' G' T' ∧ ¬ SameRow Q a o ∧ SectionRatio Q e o T' H' a) ∧
        (FrameZeros Q e o H' ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
          PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
          AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H') ∧
        (FrameZeros Q e o H' → ResolvedLine Q e o K L H') ∧
        (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
          ∃ S', PowerSpace Q e o K r S' ∧ PartnerRead Q e o R' H' S' ∧
            (∀ T', SectionSpan Q e o (fun _ => True) K T' → PartnerRead Q e o R' H' T' →
              ∀ x a, S' x a ↔ T' x a) ∧
            (FrameZeros Q e o H' ↔
              ∃ a, SectionRatio Q e o H' S' a) ∧
            (∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e ∧
              ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a))) ∧
      (∀ F' G', OperatorGain Q e o 𝓣 H F' → OperatorGain Q e o 𝓣 H G' →
        ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
        ∀ S', SectionSpan Q e o (fun _ => True) K S' → SectionProduct Q e o F' G' S' →
          ∀ x a, H' x a ↔ S' x a) ∧
      (∀ F' G' H', (∃ A', PairResolution Q e o F' A') → (∃ B', PairResolution Q e o G' B') →
        PowerSpace Q e o K r H' → SectionProduct Q e o F' G' H' →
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
            (PairResolution Q e o F' G' ↔ ∃ a, SectionRatio Q e o H' S' a))) ∧
      ∃ F' G' U' A' B' C',
        PairResolution Q e o F' G' ∧ PairResolution Q e o G' F' ∧
        (∃ V', PairResolution Q e o U' V') ∧
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
        ResolvedLine Q e o K L A' ∧ ¬ FrameZeros Q e o A' ∧
        ResolvedLine Q e o K L B' ∧ FrameZeros Q e o B' ∧
        (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧
        (¬ ∃ a, SectionRatio Q e o F' U' a) ∧ ¬ PairResolution Q e o F' U' ∧
        ¬ ResolvedLine Q e o K L C' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_product_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,𝓣,ee,origin,solution,found⟩

#print axioms particle_product_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
