import ParticleThirdReturn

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

theorem particle_third_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r t g d p n : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q e g o ∧
      (am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
        IntrinsicSum Q d p e ∧ IntrinsicSum Q d n o ∧ ¬ SameRow Q p n ∧
        IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
        ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
          SameRow Q a p ∧ SameRow Q b n) ∧
      (∀ m x y, (am_mul Q e o m x r ∧ am_mul Q e o m y g ∧ IntrinsicSum Q e y x) ↔
        SameRow Q m t ∧ SameRow Q x p ∧ SameRow Q y n) ∧
      (∃ k U l, IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧ ZLabel Q e o r l ∧
        (∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧ SameRow Q J n) ∧
        ∀ z A E F G, SameRow Q A e → ExchangeMode Q e o K U t U k k t z A E F G →
          (SameRow Q z l ↔ SameRow Q E n)) ∧
      (∃ a b z, SixthPair Q e o a b ∧ Critical Q e o a ∧ IntrinsicSum Q b z a ∧
        NormAt Q e o z t ∧ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
      (∃ x R' S' F' G' A' B' C', TableAction K R' ∧ TableAction K S' ∧
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ PairResolution Q e o F' G' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
        A' x e ∧ B' x e ∧ C' x e ∧ JointMode Q e o K R' S' r g A' ∧
        JointMode Q e o K R' S' r r B' ∧ JointMode Q e o K R' S' r g C' ∧
        CensusGain Q e o K R' S' A' n ∧ CensusGain Q e o K R' S' B' p ∧ CensusGain Q e o K R' S' C' n) ∧
      ∀ R' S', TableAction K R' → TableAction K S' →
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
        (∀ F', PowerSpace Q e o K r F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (∀ q, CensusGain Q e o K R' S' F' q ↔
          (SameRow Q q p ∧ SectionMove R' F' F') ∨ (SameRow Q q n ∧ TraceGain Q e o R' S' F' g)) ∧
          ∀ q, CensusGain Q e o K R' S' F' q →
            ∀ x y z a b c, R' x y → S' x z → F' x a → F' y b → F' z c →
              ∃ i j u v, am_mul Q e o d a i ∧ am_mul Q e o q a j ∧
                IntrinsicSum Q b c u ∧ am_mul Q e o t j u ∧ IntrinsicSum Q i j v ∧
                ∀ l, IntrinsicSum Q a u l ↔ am_mul Q e o t v l) ∧
        (∀ q, (∃ F', PowerSpace Q e o K r F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
            CensusGain Q e o K R' S' F' q) ↔
          SameRow Q q n ∨ (SameRow Q q p ∧
            ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
              (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H')) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_third_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,g,d,p,n,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,g,d,p,n,ee,origin,solution,found⟩

#print axioms particle_third_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
