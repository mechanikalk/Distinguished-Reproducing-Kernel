import ParticleContrastReturn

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

theorem particle_contrast_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k U : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (∃ i, Turn Q e o i) ∧
      (∀ j, SectionOrder Q e o K j ↔
        SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t) ∧
      (∀ x y q s p t, hs_read Q e o true e x e o q s →
        hs_read Q e o true e y e o p t →
        ∃ z l u, hs_read Q e o true e z e o l u ∧ am_mul Q e o s t u ∧
          ∀ b, am_mul Q e o s p b → IntrinsicSum Q q b l) ∧
      ∃ H W 𝓣,
      (∃ x q, ap_value Q e o x x e ∧ hs_read Q e o true e x e o q H ∧ Critical Q e o H) ∧
      (∃ x q s, ap_value Q e o x x r ∧ hs_read Q e o true e x e o q s) ∧
      IntrinsicSum Q H H e ∧ IntrinsicSum Q H W o ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧
      ProjectionTrace Q e o K r t 𝓣 o ∧ (∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K e H o W F' G') ∧
      (∀ 𝓤, SharedOperator Q e o K L 𝓤 →
        (∀ x, ∃ z, OperatorRead Q e o K 𝓤 x z) ∧
        (JoinRule Q e o K 𝓤 ↔ OrderAgreement Q e o K 𝓤) ∧
        (OrderAgreement Q e o K 𝓤 ↔ ProductRule Q e o K L 𝓤) ∧
        ((OrderAgreement Q e o K 𝓤 ∧ ProjectionTrace Q e o K r t 𝓤 o) ↔
          (∀ F' G', 𝓤 F' G' ↔ 𝓣 F' G')) ∧
        ((OrderAgreement Q e o K 𝓤 ∧ ProjectionTrace Q e o K r t 𝓤 o) ↔
          OperatorMode Q e o K L U t k t 𝓤) ∧
        ∀ x j q s z, OrderAgreement Q e o K 𝓤 →
          ap_value Q e o x x j → hs_read Q e o true e x e o q s →
          OperatorRead Q e o K 𝓤 x z →
          (SameRow Q j r → (ProjectionTrace Q e o K r t 𝓤 o ↔ SameRow Q z o)) ∧
          (Critical Q e o s → (ProjectionTrace Q e o K r t 𝓤 o ↔ am_mul Q e o s s z))) ∧
      (∀ x j q s z, ap_value Q e o x x j → hs_read Q e o true e x e o q s →
        OperatorRead Q e o K 𝓣 x z →
        (∃ v, am_mul Q e o H q v ∧ IntrinsicSum Q z v s) ∧
        (SameRow Q z o ↔ SameRow Q j r) ∧
        (Critical Q e o s ↔ SameRow Q j e) ∧ (Critical Q e o s ↔ am_mul Q e o H H z)) ∧
      (ExchangeReading Q e o K L U t k t 𝓣 ∧ ProductRule Q e o K L 𝓣 ∧ ChangesSection Q 𝓣) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 →
        ∃ a b l 𝓤, SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧
          OperatorMode Q e o K L U t k l 𝓤 ∧
          ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G'))) ∧
      ((∀ j, SectionOrder Q e o K j → ∃ b, (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_contrast_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,U,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,U,ee,origin,solution,found⟩

#print axioms particle_contrast_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
