import ParticleTripodReturn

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

theorem particle_tripod_model :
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
      (∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o) ∧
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
          (∀ Φ, Coupling Q e o t K Φ ↔
              (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
              (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          let resolution := fun (i : X) (F' : X → X → Prop) =>
            let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
              ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
                ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
            (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
              Equivalent (OuterReading Q e o F' H' x) H') ∧
            (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
          resolution o F' ∧ resolution e G' ∧
          CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
          (¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S') ∧
          (∃ Z', ReverseReading K L Z' ∧ (∀ x y, Z' x y → K x y e ∧ L x y e) ∧ Z' e f) ∧
          let exchange := fun T' : X → X → Prop =>
            TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
            ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
          (∃ T', exchange T') ∧ ∀ T', exchange T' →
            (∀ H', PowerSpace Q e o K r H' → (∃ u v, H' u v ∧ ¬ SameRow Q v o) →
              SectionMove T' H' H' → (∃ V', SplitMotion Q K H' V') →
              (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧ ColumnPair Q e o K r H' I' o) →
              ∃ c, Aligned Q e c ∧ ¬ SameRow Q c o ∧
                CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o c H') ∧
                ∀ b, Aligned Q e b → CyclicAxis Q e o r t K x y z R' T' (SectionScale Q e o b H') → SameRow Q b c) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
              PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
                ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
                  ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) ∧
            (∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
              ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
            (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
              ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
              CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
              PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
              PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
              U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
              (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
              ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
                (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
                  FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
            (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
              PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
            ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
              SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
              Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
              (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
              (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
                (∀ x, SectionAdd Q (SectionScale Q e o a H')
                  (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
                SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
              ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
              ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
              ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
              ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
                ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
                ColumnPair Q e o K r J' J' l) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_tripod_return (polar_recover sol ee)).2 e ee
  obtain ⟨f,r,t,k,g,h,l,p,d,found⟩ := result
  exact ⟨X,Q,e,o,K,L,f,r,t,k,g,h,l,p,d,ee,origin,solution,found⟩

#print axioms particle_tripod_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
