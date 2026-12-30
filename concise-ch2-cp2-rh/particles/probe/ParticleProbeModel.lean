import ParticleProbeReturn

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

/-- A closed witness to the two ratios, reconstruction and mixing. -/
theorem particle_probe_model :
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
          let change := fun (T' R' U' : X → X → Prop) =>
            ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
          let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
            ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
              CensusGain Q e o K R' S' C' q
          let probe := measure F' R' S'
          let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
          let one := fun (Φ : X → X → X → Prop) (D' : X → X → Prop) =>
            ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
              ∀ J', PowerSpace Q e o K r J' →
                (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J'
          let moved := fun (T' U' V' W' Z' : X → X → Prop) =>
            TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
            change T' R' U' ∧ change T' S' V' ∧
            (∀ u v, U' u v ↔ V' v u) ∧
            (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
            PairResolution Q e o W' Z' ∧ PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
            SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧
            MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b
          ¬ Equivalent R' S' ∧
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ Φ, Coupling Q e o t K Φ → live Φ →
            (∀ q, probe Φ q ↔
              (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) ∧
            (probe Φ l ↔ one Φ F') ∧ (probe Φ p ↔ one Φ G') ∧
            (probe Φ l ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
            (probe Φ p ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) ∧
            (∀ q u, probe Φ q → probe Φ u → SameRow Q q u)) ∧
          (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
            (∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
            (∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
            ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → live Φ → live Ψ →
            (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ q, probe Φ q → probe Ψ q →
              ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
            Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
            Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
            (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
            (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) ∧
          (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
            (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
            Φ e x e ∧ ¬ Ψ e x e ∧ Ψ f x e ∧ ¬ Φ f x e ∧ probe Φ l ∧ probe Ψ p) ∧
          (∀ T', TableAction K T' →
            (∃ U' V' W' Z', moved T' U' V' W' Z') ∧
            ∀ U' V' W' Z', moved T' U' V' W' Z' →
              (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
              (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
              (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
                Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
                Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
                (∀ q, probe (OuterReading Q e o W' H') q ↔
                  (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
                (∀ q, probe (OuterReading Q e o Z' H') q ↔
                  (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R'))) ∧
              ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
                ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
                  (∀ x y u v, T' x u → T' y v → ∀ z,
                    (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
                    (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
                  (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
                  (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)) ∧
          (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' R') ∧
          (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' S') ∧
          ∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ U' V' W' Z', moved (AreaOutput Q e o f H') U' V' W' Z' ∧
              ¬ Equivalent U' R' ∧ ¬ Equivalent U' S' ∧
              (∃ i j k b c s, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e ∧
                W' e j ∧ Z' e b ∧ W' f c ∧ Z' f s ∧ IntrinsicSum Q j s o ∧
                (∃ u, am_mul Q e o r i u ∧ IntrinsicSum Q u b o) ∧ am_mul Q e o r k c ∧
                ¬ W' e o ∧ ¬ Z' e o) ∧
              ∀ D', PowerSpace Q e o K r D' → (∃ y z, D' y z ∧ ¬ SameRow Q z o) →
                (¬ ∃ q, probe (OuterReading Q e o W' D') q) ∧
                (¬ ∃ q, probe (OuterReading Q e o Z' D') q) ∧
                (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
                (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_probe_return (polar_recover sol ee)).2 e ee
  obtain ⟨f,r,t,k,g,h,l,p,d,found⟩ := result
  exact ⟨X,Q,e,o,K,L,f,r,t,k,g,h,l,p,d,ee,origin,solution,found⟩

#print axioms particle_probe_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
