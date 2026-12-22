import ParticleDiagonalReturn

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

theorem particle_diagonal_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H g : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧ IntrinsicSum Q e g o ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      (∃ i j, PlaneFrame Q e o e i j) ∧
      (¬ ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧
        ∀ x a, F' x a → ∃ n, NormAt Q e o a n ∧ ap_value Q e o x x n) ∧
      (∃ F' G', PairResolution Q e o F' G' ∧ F' e e ∧ G' e o ∧ ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (∃ F' G', OutputRows Q F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
        DiagonalPair Q e o F' G' ∧ (¬ SectionSpan Q e o (fun _ => True) K F') ∧
        ¬ PairResolution Q e o F' G') ∧
      (∀ F' G', PairResolution Q e o F' G' ↔ SectionSpan Q e o (fun _ => True) K F' ∧
        SectionSpan Q e o (fun _ => True) K G' ∧ DiagonalPair Q e o F' G') ∧
      (∀ F' G', SectionSpan Q e o (fun _ => True) K F' → SectionSpan Q e o (fun _ => True) K G' →
        ∀ i j, PlaneFrame Q e o e i j →
          ((∀ x, ∃ y z, JointReading Q e o i j F' G' x y ∧ K x x z ∧ K y y z) ↔ PairResolution Q e o F' G') ∧
          (PairResolution Q e o F' G' ↔ TableAction K (JointReading Q e o i j F' G')) ∧
          (PairResolution Q e o F' G' ↔ TableAction L (JointReading Q e o i j F' G'))) ∧
      (∀ F' G', PairResolution Q e o F' G' →
        OperatorGain Q e o 𝓣 H F' ∧ OperatorGain Q e o 𝓣 H G' ∧
        (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
        (G' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o G' G' H') ∧
        (¬ ∃ a, SectionRatio Q e o F' G' a) ∧
        (∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ PartnerRead Q e o R' F' G') ∧
        ∃ u v, PlaneFrame Q e o e u v ∧ (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
          (∀ x a, G' x a ↔ ap_value Q e o x v a) ∧ F' u e ∧ F' v o ∧ G' u o ∧ G' v e) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      ∀ F' G' A' B', PairResolution Q e o F' G' → PairResolution Q e o A' B' →
        ∃ R', TableAction K R' ∧ TableAction L R' ∧
          (∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) ∧
          ∀ S', TableAction K S' →
            (∀ x y, S' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) →
              Equivalent R' S' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_diagonal_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,g,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,g,𝓣,ee,origin,solution,found⟩

#print axioms particle_diagonal_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
