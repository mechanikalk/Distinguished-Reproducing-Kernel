import ParticleAlternatingReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_alternating_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (f r t k g h l p : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      (∃ d, am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e) ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x F' G' A' B' R' S',
        PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
        (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
        (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
        (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
        TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
        (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
        (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
        (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ Φ, ProductReading Q e o K L Φ →
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
            (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
            (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
        (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
          ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
            (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
        (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
          Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
            Equivalent T' (am_mul Q e o n)) ∧
        (∀ Φ, Coupling Q e o t K Φ ↔
            (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
            (∀ x, PowerSpace Q e o K r (Φ x))) ∧
        (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
          (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
        (∀ R', TableAction K R' → ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
          (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
          ∀ x y u v a b, R' x u → R' y v → wa Q e f o x y a →
            am_mul Q e o d a b → wa Q e f o u v b) ∧
        (∃ s, Turn Q e o s) ∧
        (∀ s, Turn Q e o s → ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
        (∀ Φ, Coupling Q e o t K Φ →
          ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
            ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
          (∀ s, (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
            Aligned Q e s ∧ ∀ x y, Φ x y o) ∧
          (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
            ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) → ∀ j, SectionOrder Q e o K j →
            ((∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
              ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t)) ∧
          ∀ Z', PowerSpace Q e o K e Z' → AreaProduct Q e o f Φ Z' →
            (∀ R' d h k, TableAction K R' → PlaneDet Q e o f R' d →
              Aligned Q e h → am_mul Q e o d h k →
              (MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k)) ∧
            (∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
              (AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ)) ∧
            ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o) ∧
            ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
              (∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' → R' e e →
                AxisPhase Q e o R' s → ((∃ h, JointGain Q e o R' Φ h) ↔
                  JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
              ∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
                (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
                (SameRow Q i r ∧ JointWeight Q e o K L r Φ)))) ∧
        let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
        let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
          AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
          ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
            ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
              ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
        (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
          ¬ JointWeight Q e o K L e Ψ) ∧
        (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
          ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
            R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_alternating_return (polar_recover sol ee)).2 e ee
  obtain ⟨f,r,t,k,g,h,l,p,found⟩ := result
  exact ⟨X,Q,e,o,K,L,f,r,t,k,g,h,l,p,ee,origin,solution,found⟩

#print axioms particle_alternating_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
