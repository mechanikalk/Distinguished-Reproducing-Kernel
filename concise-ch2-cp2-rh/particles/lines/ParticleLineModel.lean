import ParticleLineReturn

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

theorem particle_line_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∀ R', TableAction K R' → R' e e →
        ∃ s, NormAt Q e o s e ∧ AxisPhase Q e o R' s ∧ ∀ t, AxisPhase Q e o R' t → SameRow Q t s) ∧
      (∀ s, NormAt Q e o s e →
        ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
      (∀ j n, (SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ↔
          (SameRow Q j o ∧ SameRow Q n o) ∨
          (SameRow Q j e ∧ (SameRow Q n o ∨ SameRow Q n e)) ∨
          (SameRow Q j r ∧ (SameRow Q n o ∨ SameRow Q n e ∨ SameRow Q n r)) ∨
          (SameRow Q j t ∧ (SameRow Q n o ∨ SameRow Q n e ∨ SameRow Q n r ∨ SameRow Q n t)))) ∧
      (∀ i, Turn Q e o i →
        (∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' i) ∧
        ∀ R', TableAction K R' → TableAction L R' → R' e e → AxisPhase Q e o R' i →
          (∀ F', SectionSpan Q e o (fun _ => True) K F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
            ((∃ u h, SectionGain Q e o F' i u ∧ MotionGain Q e o R' F' h) ↔
              ∃ j n, SectionOrder Q e o K j ∧ PowerSpace Q e o K j F' ∧
                rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F')) ∧
          ∀ u h, (LiveFamily Q o (fun F' => SectionSpan Q e o (fun _ => True) K F' ∧
              SectionGain Q e o F' i u ∧ MotionGain Q e o R' F' h) ↔
              ∃ j n, SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ∧
              rpow_at Q e o i j u ∧ rpow_at Q e o i n h) ∧
            ∀ F' G', SectionSpan Q e o (fun _ => True) K F' →
              (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
              SectionGain Q e o F' i u → MotionGain Q e o R' F' h →
              SectionSpan Q e o (fun _ => True) K G' → SectionGain Q e o G' i u →
              MotionGain Q e o R' G' h → ∃ l, SectionRatio Q e o F' G' l ∧ ∀ p, SectionRatio Q e o F' G' p → SameRow Q p l) ∧
      (∃ x H' F' G' A' B' C' D' U' V' W',
        let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
        PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
        (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
        hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
        hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
        SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
        SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V') ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      ∀ j, SectionOrder Q e o K j →
        (∀ n, (rc_count Q e o n ∧ ShellProjection Q e o j n ↔
            SectionOrder Q e o K n ∧ ∃ F', PowerSpace Q e o K j F' ∧
              (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L n F')) ∧
        (∀ F', PowerSpace Q e o K j F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (UnitLine Q e o K L F' ↔ ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F') ∧
          ∀ i R', Turn Q e o i → TableAction K R' → TableAction L R' → R' e e → AxisPhase Q e o R' i →
            (UnitLine Q e o K L F' ↔ ∃ h, MotionGain Q e o R' F' h)) ∧
        ∃ b, (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
          (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
          (∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
          ∀ n F', rc_count Q e o n → ShellProjection Q e o j n → PowerSpace Q e o K j F' →
            (∃ x z, F' x z ∧ ¬ SameRow Q z o) → AxisWeight Q e o K L n F' →
            ∃ m, rc_count Q e o m ∧ ShellProjection Q e o j m ∧ IntrinsicSum Q n m j ∧
              (∀ l, IntrinsicSum Q n l j → SameRow Q l m) ∧
              (∀ u v, IntrinsicSum Q b n u → IntrinsicSum Q b m v → IntrinsicSum Q u v r) ∧
              (IntrinsicSum Q b n e ↔ SameRow Q n m) ∧
              (SameRow Q n m ↔ (SameRow Q j o ∧ SameRow Q n o) ∨ (SameRow Q j r ∧ SameRow Q n e)) ∧
              ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
                ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o R' F' G' ∧
                  (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G' ∧
                  ((∃ a, SectionRatio Q e o F' G' a) ↔ SameRow Q n m) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_line_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,𝓣,ee,origin,solution,found⟩

#print axioms particle_line_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
