import ParticleOperatorReturn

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

/-- Realize the entire result on one common carrier. -/
theorem particle_operator_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k U : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧
      TransferTest Q e o K r t t r e ∧ ReportRates Q e o K r t U t U k k t ∧
      (∃ F' G' H', PowerSpace Q e o K e F' ∧ PowerSpace Q e o K r G' ∧
      PowerSpace Q e o K t H' ∧ F' e e ∧ G' e e ∧ H' e e ∧ F' o o ∧ G' o o ∧ H' o o ∧
      SectionProduct Q e o F' F' G' ∧ SectionProduct Q e o F' G' H') ∧
      (VariableAtom Q e o K L (PowerSpace Q e o K e) ∧ ¬ ProductMember Q e o K L (PowerSpace Q e o K e)) ∧
      (∀ 𝒮, (VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ (∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F')) ∧
      (∀ 𝓣, SharedOperator Q e o K L 𝓣 ↔
        ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
      (∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')) ∧
      (∀ I J N W, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
        SharedOperator Q e o K L (WeightedSections Q e o K I J N W)) ∧
      (∀ 𝓣 𝒮, SharedOperator Q e o K L 𝓣 → SharedAtom Q e o K L 𝒮 →
        ∃ l, Aligned Q e l ∧
        (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o l y z) ∧
        ∀ u, (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o u y z) →
          SameRow Q u l) ∧
      (∀ 𝓣 𝓤, SharedOperator Q e o K L 𝓣 → SharedOperator Q e o K L 𝓤 →
        ((∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') ↔ ∀ a, SectionOrder Q e o K a →
      ∃ x z, ap_value Q e o x x a ∧ OperatorRead Q e o K 𝓣 x z ∧ OperatorRead Q e o K 𝓤 x z)) ∧
      (∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔ ∃ 𝒮 a b, SharedAtom Q e o K L 𝒮 ∧ SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 → ∃ a b l 𝓣,
        SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b ∧ OperatorMode Q e o K L U t k l 𝓣 ∧
        ((VariableAtom Q e o K L 𝒮 ∧ ¬ ProductMember Q e o K L 𝒮) ↔ SameRow Q l t)) ∧
      (∀ 𝓣 𝓤 l z, OperatorMode Q e o K L U t k l 𝓣 → OperatorMode Q e o K L U t k z 𝓤 →
        ((∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G') ↔ SameRow Q l z)) ∧
      (∃ A B C, SameRow Q A t ∧ ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
        ∀ l, (∃ 𝓣, OperatorMode Q e o K L U t k l 𝓣) ↔ SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C) ∧
      ∃ 𝓣, OperatorMode Q e o K L U t k t 𝓣 ∧
        ∀ 𝓤, OperatorMode Q e o K L U t k t 𝓤 → ∀ F' G', 𝓣 F' G' ↔ 𝓤 F' G' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_operator_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,U,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,U,ee,origin,solution,found⟩

#print axioms particle_operator_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
