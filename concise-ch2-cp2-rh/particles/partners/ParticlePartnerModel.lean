import ParticlePartnerReturn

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

theorem particle_partner_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k g H : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ j, SectionOrder Q e o K j ↔
        SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ j, SectionOrder Q e o K j → ∃ b,
        (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      (∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∃ F' G', PairResolution Q e o F' G') ∧
      (∀ F' G', PairResolution Q e o F' G' ↔
        (∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        SectionSpan Q e o (fun _ => True) K G' ∧
        ∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧
          PartnerRead Q e o R' F' G') ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        (∀ S', ReverseReading K L S' → (∀ x y, S' x y → K x y e ∧ L x y e) →
          ∃ a, NormAt Q e o a e ∧
            (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
            (∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a) ∧
            ∀ j, SectionOrder Q e o K j → ∃ m, rpow_at Q e o a j m ∧ NormAt Q e o m e ∧
              ∀ F' G' H', PowerSpace Q e o K j F' →
                SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
                PartnerRead Q e o R' F' G' → PartnerRead Q e o S' F' H' →
                SectionRatio Q e o H' G' m ∧
                ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∀ b, SectionRatio Q e o H' G' b → SameRow Q b m)) ∧
        (∀ a, NormAt Q e o a e →
          ∃ S', ReverseReading K L S' ∧ (∀ x y, S' x y → K x y e ∧ L x y e) ∧
            ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o a z y) ∧
        ∀ j, SectionOrder Q e o K j →
          (rpow_at Q e o g j e ↔ SameRow Q j o ∨ SameRow Q j r) ∧
          (rpow_at Q e o g j g ↔ SameRow Q j e ∨ SameRow Q j t) ∧
          (∀ i, Turn Q e o i → ∃ u, rpow_at Q e o i j u ∧
            (am_star Q e o u u ↔ rpow_at Q e o g j e) ∧
            ((∃ v, am_star Q e o u v ∧ IntrinsicSum Q u v o) ↔ rpow_at Q e o g j g)) ∧
          (∀ F', PowerSpace Q e o K j F' →
            ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o R' F' G' ∧
              ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∃ y b, G' y b ∧ ¬ SameRow Q b o) ∧
              (∀ U', SectionSpan Q e o (fun _ => True) K U' → PartnerRead Q e o R' F' U' →
                ∀ y b, G' y b ↔ U' y b) ∧
              ∃ H' l, PowerSpace Q e o K j H' ∧ PartnerRead Q e o R' G' H' ∧
                rpow_at Q e o g j l ∧ SectionRatio Q e o F' H' l) ∧
          (rpow_at Q e o g j e ↔ ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
            PartnerRead Q e o R' F' F') ∧
          (rpow_at Q e o g j g ↔ ∀ F' G', PowerSpace Q e o K j F' → SectionSpan Q e o (fun _ => True) K G' →
            PartnerRead Q e o R' F' G' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
            ¬ ∃ a, SectionRatio Q e o F' G' a) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_partner_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,g,H,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,g,H,𝓣,ee,origin,solution,found⟩

#print axioms particle_partner_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
