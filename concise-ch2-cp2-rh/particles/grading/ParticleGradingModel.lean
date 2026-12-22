import ParticleGradingReturn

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

/-- Realize both branches and all simultaneous comparisons
    on one carrier. -/
theorem particle_grading_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k U : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (∃ i, Turn Q e o i) ∧
      (∀ j, SectionOrder Q e o K j ↔
        SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ 𝓤 I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
        (∀ F' G', 𝓤 F' G' ↔ WeightedSections Q e o K I J N W F' G') →
        (ProductRule Q e o K L 𝓤 ↔ SameRow Q I e ∧ ∃ d, IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W)) ∧
      (∀ 𝓣 l, (ExchangeReading Q e o K L U t k l 𝓣 ∧ ProductRule Q e o K L 𝓣) ↔
      OperatorMode Q e o K L U t k l 𝓣 ∧ (SameRow Q l o ∨ SameRow Q l t)) ∧
      (∀ 𝓣 l, (ExchangeReading Q e o K L U t k l 𝓣 ∧ ProductRule Q e o K L 𝓣 ∧ ChangesSection Q 𝓣) ↔
      OperatorMode Q e o K L U t k l 𝓣 ∧ SameRow Q l t) ∧
      (∃ 𝓤, ExchangeReading Q e o K L U t k o 𝓤 ∧ ProductRule Q e o K L 𝓤 ∧
        ∀ F' G', 𝓤 F' G' → Equivalent F' G') ∧
      (∀ i u, Turn Q e o i →
        (LiveFamily Q o (fun F' => SectionSpan Q e o (fun _ => True) K F' ∧ SectionGain Q e o F' i u) ↔
          ∃ j, SectionOrder Q e o K j ∧ rpow_at Q e o i j u)) ∧
      (∀ i j u, Turn Q e o i → SectionOrder Q e o K j → rpow_at Q e o i j u →
        (am_star Q e o u u ↔ SameRow Q j o ∨ SameRow Q j r) ∧
        ((∃ v, am_star Q e o u v ∧ IntrinsicSum Q u v o) ↔ SameRow Q j e ∨ SameRow Q j t)) ∧
      ∃ 𝓣, (ExchangeReading Q e o K L U t k t 𝓣 ∧ ProductRule Q e o K L 𝓣 ∧ ChangesSection Q 𝓣) ∧
      (∀ 𝓤 l, (ExchangeReading Q e o K L U t k l 𝓤 ∧ ProductRule Q e o K L 𝓤 ∧ ChangesSection Q 𝓤) →
        SameRow Q l t ∧ (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G')) ∧
      (∀ x y F' G' a b, 𝓣 (fun u z => K u y z) F' → 𝓣 (fun u z => K u x z) G' →
        F' x a → G' y b → am_star Q e o a b) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 →
        ∃ a b l 𝓤, SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧
          OperatorMode Q e o K L U t k l 𝓤 ∧
          ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G'))) ∧
      ((∀ j, SectionOrder Q e o K j → ∃ b, (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∀ i j u b, Turn Q e o i → SectionOrder Q e o K j →
        rpow_at Q e o i j u → (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) →
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          (SectionGain Q e o F' i u ↔ SectionPower Q e o F' j) ∧
          (SectionPower Q e o F' j ↔ OperatorGain Q e o 𝓣 b F')) ∧
      ∀ i, Turn Q e o i → ∃ g p J W,
        IntrinsicSum Q e g o ∧ IntrinsicSum Q i p o ∧ am_star Q e o i p ∧
        IntrinsicSum Q J J e ∧ IntrinsicSum Q J W o ∧
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          (SectionGain Q e o F' i e ↔ OperatorGain Q e o 𝓣 e F') ∧
          (SectionGain Q e o F' i i ↔ OperatorGain Q e o 𝓣 J F') ∧
          (SectionGain Q e o F' i g ↔ OperatorGain Q e o 𝓣 o F') ∧
          (SectionGain Q e o F' i p ↔ OperatorGain Q e o 𝓣 W F') := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_grading_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,U,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,U,ee,origin,solution,found⟩

#print axioms particle_grading_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
