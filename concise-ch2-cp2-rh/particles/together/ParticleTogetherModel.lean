import ParticleTogetherReturn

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A closed solution realizing the two tests and their surviving tables. -/
theorem particle_together_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (f r t k g h l p d : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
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
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
            ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
              CensusGain Q e o K R' S' C' q
          let probe := measure F' R' S'
          let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o)) ∧
          (∀ Φ T', Coupling Q e o t K Φ → TableAction K T' →
            ∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧
              ∀ Θ, CouplingMove T' Θ Φ → ∀ x, Equivalent (Ψ x) (Θ x)) ∧
          (∀ T', TableAction K T' →
            (∀ u v, T' e u → T' f v → ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) →
            ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
              (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            (∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
              ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) ∧
            ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
              CouplingMove (AreaOutput Q e o f H') Ψ Φ →
              (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
              ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
                (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
                  SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
                (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
                  ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                    CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o))) ∧
          (∀ Φ, Coupling Q e o t K Φ → live Φ →
            (((∃ q, CoupledTrace Q e o R' S' Φ q) ∧
              ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                ∃ s, CoupledTrace Q e o R' S' Θ s) ↔ ∀ x, Φ x x o)) ∧
          (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
            (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
            probe Φ l ∧ probe Ψ p ∧ CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ∧
            ∀ H' I' J', cycle H' I' J' → read H' I' J' →
              let T' := AreaOutput Q e o f H'
              (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Θ Φ ∧ ¬ CoupledTrace Q e o R' S' Θ e) ∧
              (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Φ Θ ∧ ¬ CoupledTrace Q e o R' S' Θ e)) ∧
          (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
            (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
            ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∃ s, Turn Q e o s) ∧
          (∀ s, Turn Q e o s → ∃ T', TableAction K T' ∧ TableAction L T' ∧ T' e e ∧ AxisPhase Q e o T' s) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
              ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
            ((∀ x, Φ x x o) → live Φ →
              (∀ x, ¬ SameRow Q x o → ∃ y z, Φ x y z ∧ ¬ SameRow Q z o) ∧
              (∀ T' U' V' W', TableAction K T' →
                (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
                (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
                SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) ∧
              (∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
                (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨ (SameRow Q i r ∧ JointWeight Q e o K L r Φ))) ∧
              (∀ s T', Turn Q e o s → TableAction K T' → TableAction L T' → T' e e → AxisPhase Q e o T' s →
                ((∃ h, JointGain Q e o T' Φ h) ↔ JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
              (¬ ∃ q, probe Φ q) ∧
              Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
              Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
              (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
              (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
              ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
                OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z)) ∧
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
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_together_return (polar_recover sol ee)).2 e ee
  obtain ⟨f,r,t,k,g,h,l,p,d,found⟩ := result
  exact ⟨X,Q,e,o,K,L,f,r,t,k,g,h,l,p,d,ee,origin,solution,found⟩

#print axioms particle_together_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
