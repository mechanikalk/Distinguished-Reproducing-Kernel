import ParticleSquareReturn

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

theorem particle_square_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H g : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧ IntrinsicSum Q e g o ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' →
        ((∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G') ↔
          ∃ a u, H' o a ∧
            (∀ x y z, ap_value Q e o x u y → H' x z → IntrinsicSum Q a y z) ∧
            ∀ b v, H' o b → (∀ x y z, ap_value Q e o x v y → H' x z → IntrinsicSum Q b y z) →
              SameRow Q a b ∧ SameRow Q u v)) ∧
      (∀ F', SectionSpan Q e o (fun _ => True) K F' →
        ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
          ∃ u, ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
          OperatorGain Q e o 𝓣 H F') ∧
        ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
          ∃ 𝒮, VariableAtom Q e o K L 𝒮 ∧ (¬ ProductMember Q e o K L 𝒮) ∧ 𝒮 F') ∧
        ((∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          ((F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
            ((∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
              TwoPartnerLines Q e o K L F' ∧ ¬ KeepsPartnerLine Q e o K L F')))) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        (∃ F' G', PairResolution Q e o F' G' ∧ PartnerRead Q e o R' F' G' ∧
          F' e e ∧ G' e o ∧ ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
        (∃ F' G', PowerSpace Q e o K r F' ∧ F' e e ∧ F' o o ∧
          SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' ∧ G' e o ∧
          (¬ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
          ¬ ∃ A', PairResolution Q e o F' A') ∧
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' ∧
            (∀ B', SectionSpan Q e o (fun _ => True) K B' → PartnerRead Q e o R' F' B' → Equivalent G' B') ∧
            ((∃ A', PairResolution Q e o F' A') ↔ PairResolution Q e o F' G') ∧
            ∀ x, ap_value Q e o x x e → (PairResolution Q e o F' G' ↔
              (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
              (∃ a b p q, F' x a ∧ G' x b ∧ NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q e))) ∧
      ∀ F' G' A' B', PairResolution Q e o F' G' → PairResolution Q e o A' B' →
        ∃ R', TableAction K R' ∧ TableAction L R' ∧
          (∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) ∧
          ∀ S', TableAction K S' →
            (∀ x y, S' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) →
              Equivalent R' S' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_square_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,g,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,g,𝓣,ee,origin,solution,found⟩

#print axioms particle_square_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
