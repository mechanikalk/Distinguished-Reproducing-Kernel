import ParticleCenterReturn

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

theorem particle_center_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (r t k g h d p n : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
      IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a n ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b n) ∧
      (∃ T', ReverseReading K L T' ∧ ∀ x y, T' x y → K x y e ∧ L x y e) ∧
      (∀ j i, Position Q e o K j i ↔
        ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
          SectionOrder Q e o K i ∧ AxisWeight Q e o K L i F') ∧
      (∀ F' G' H', SectionSpan Q e o (fun _ => True) K F' →
          SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          let order := fun (A B C W : X → X → Prop) =>
            (∀ x a b c i z, A x a → B x b → C x c → am_mul Q e o a b i →
              (W x z ↔ am_mul Q e o i c z)) ∧
            ∀ I D, SectionSpan Q e o (fun _ => True) K I → SectionSpan Q e o (fun _ => True) K D →
              SectionProduct Q e o A B I →
              (SectionProduct Q e o I C D ↔ Equivalent D W) ∧
              (SectionProduct Q e o C I D ↔ Equivalent D W)
          ∃ W' : X → X → Prop, (∀ x, ∃ z, W' x z) ∧ order F' G' H' W' ∧ order G' F' H' W' ∧
            order G' H' F' W' ∧ order H' G' F' W' ∧ order H' F' G' W' ∧ order F' H' G' W') ∧
      (∀ x a b y z, ¬ SameRow Q x o → am_mul Q e o a x y → am_mul Q e o b x z →
        (SameRow Q y z ↔ SameRow Q a b)) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
        ∃ u v, am_mul Q e o a a u ∧ am_mul Q e o b b v ∧
        ¬ SameRow Q u e ∧ ¬ SameRow Q v e ∧ ¬ SameRow Q u v ∧
        am_mul Q e o u u v ∧ am_mul Q e o v v u ∧ am_mul Q e o u v e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s u ∨ SameRow Q s v) ∧
        (∀ s, hs_cube Q e o s e → hs_central K (am_mul Q e o s) ∧
          hs_central L (am_mul Q e o s) ∧
          ∀ H', PowerSpace Q e o K t H' → SectionMove (am_mul Q e o s) H' H') ∧
        (∀ F', SectionSpan Q e o (fun _ => True) K F' →
          ∃ A' B' C' D', PowerSpace Q e o K o A' ∧ PowerSpace Q e o K e B' ∧
            PowerSpace Q e o K r C' ∧ PowerSpace Q e o K t D' ∧ RayParts Q e o F' A' B' C' D' ∧
            (SectionMove (am_mul Q e o u) F' F' ↔
              (∀ x z, B' x z → SameRow Q z o) ∧ (∀ x z, C' x z → SameRow Q z o)) ∧
            (SectionMove (am_mul Q e o u) F' F' ↔ Equivalent F' (SectionAdd Q A' D'))) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ SectionMove R' D' D' ∧ SectionMove R' U' U' ↔
            hs_central K R' ∧ hs_central L R' ∧
              ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ∧
            ((TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o u) ∨
                Equivalent R' (am_mul Q e o v))) ∧
          ∀ Φ, ProductReading Q e o K L Φ →
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
            ∀ j i z, Position Q e o K j i → Φ j i z →
              (∀ c, IntrinsicSum Q z c i ↔ am_mul Q e o t c j) ∧
              ∀ J', PowerSpace Q e o K j J' → (∃ y l, J' y l ∧ ¬ SameRow Q l o) →
                (∀ l, MotionGain Q e o (am_mul Q e o u) J' l ↔ rpow_at Q e o u j l) ∧
                (MotionGain Q e o (am_mul Q e o u) J' u ↔ IntrinsicSum Q z d i) ∧
                (MotionGain Q e o (am_mul Q e o u) J' v ↔ IntrinsicSum Q z p i) ∧
                (SectionMove (am_mul Q e o u) J' J' ↔ SameRow Q z i ∨ IntrinsicSum Q z e i) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_center_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,g,h,d,p,n,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,g,h,d,p,n,ee,origin,solution,found⟩

#print axioms particle_center_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
