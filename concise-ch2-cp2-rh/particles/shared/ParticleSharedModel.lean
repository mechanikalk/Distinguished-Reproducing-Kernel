import ParticleSharedReturn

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

/-- Closed realization, including examples on both sides of the cube test. -/
theorem particle_shared_model :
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
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o F' H') ∧
              ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
            Equivalent (OuterReading Q e o F' H' x) H') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o G' H') ∧
              ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
            Equivalent (OuterReading Q e o G' H' x) H') ∧
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
          let apart := fun (H' I' : X → X → Prop) =>
            (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
          let live := fun (H' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
            ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
          let carries := fun (T' U' H' V' C' : X → X → Prop) =>
            ∀ x u y v, T' x u → T' y v → ∀ z,
              OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
          let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
          let mirror := fun (H' C' : X → X → Prop) =>
            ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
          let sameCube := fun (H' C' : X → X → Prop) =>
            ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
          let closes := fun (H' : X → X → Prop) =>
            ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
          let lands := fun (T' H' I' J' U' A' V' : X → X → Prop) =>
            carries T' U' A' V' H' ∨ carries T' U' A' V' I' ∨ carries T' U' A' V' J'
          let stays := fun (T' H' I' J' A' : X → X → Prop) =>
            (lands T' H' I' J' F' A' F' ∨ lands T' H' I' J' F' A' G') ∧
            (lands T' H' I' J' G' A' F' ∨ lands T' H' I' J' G' A' G')
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            read I' J' H' ∧ read J' H' I' ∧
            TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
            TableAction L (AreaOutput Q e o f J')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
              am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
              ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
              apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
          (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
            exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
            ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            (∀ C', exactGraph C' → (sameCube H' C' ↔
              Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
            (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) ∧
          (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
            cycle A' B' C' → read A' B' C' →
            (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
            (mirror H' A' → mirror I' C' ∧ mirror J' B')) ∧
          (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ mirror H' H' ∧ closes H') ∧
          (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ ¬ closes H') ∧
          ∃ W', TableAction K W' ∧ TableAction L W' ∧ W' e f ∧ W' f e ∧
          (∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) ∧
          (∀ s, hs_cube Q e o s e →
            TableAction K (am_mul Q e o s) ∧ TableAction L (am_mul Q e o s) ∧
            TableAction K (Chain W' (am_mul Q e o s)) ∧ TableAction L (Chain W' (am_mul Q e o s)) ∧
            Equivalent (Chain (Reverse W') (Chain W' (am_mul Q e o s))) (am_mul Q e o s)) ∧
          (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
            ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) ∧
          (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
            (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
              fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) ∧
          (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
            (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
              fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) ∧
          (∀ T' H' I' J', TableAction K T' → cycle H' I' J' → read H' I' J' →
            (stays T' H' I' J' H' ∧ stays T' H' I' J' I' ∧ stays T' H' I' J' J' ↔
              fixed T' ∨ (fixed (Chain (Reverse W') T') ∧ closes H'))) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_shared_return (polar_recover sol ee)).2 e ee
  obtain ⟨f,r,t,k,g,h,l,p,d,found⟩ := result
  exact ⟨X,Q,e,o,K,L,f,r,t,k,g,h,l,p,d,ee,origin,solution,found⟩

#print axioms particle_shared_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
