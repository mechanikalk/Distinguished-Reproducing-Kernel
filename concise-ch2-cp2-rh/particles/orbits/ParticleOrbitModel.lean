import ParticleOrbitReturn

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

theorem particle_orbit_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r t k H : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      (∃ i, Turn Q e o i) ∧ IntrinsicSum Q H H e ∧
      (∀ a b, ProjectionCensus Q e o e a b ↔ SameRow Q a r ∧ SameRow Q b k) ∧
      (∀ c, ReportRectangle Q e o e e c ↔ SameRow Q c k) ∧
      SharedOperator Q e o K L 𝓣 ∧ OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o ∧
      ((∀ j, SectionOrder Q e o K j → ∃ b,
          (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
          (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
          ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
        ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
          ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∀ F' u, (∀ x a, F' x a ↔ ap_value Q e o x u a) →
        ∃ n q s m B C D d, DegreeRow Q e o K u n q s m B C D ∧ IntrinsicSum Q q d s ∧
          ((∃ G', PairResolution Q e o F' G') ↔ Critical Q e o s) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ SameRow Q m D ∧ SameRow Q B C) ∧
          ((∃ G', PairResolution Q e o F' G') ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ F', SectionSpan Q e o (fun _ => True) K F' →
        SharedRay Q e o K L F' F' ∧
        (ResolvedLine Q e o K L F' ↔
          ∃ j n G', SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ∧
            PowerSpace Q e o K j G' ∧ (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧
            AxisWeight Q e o K L n G' ∧ SharedRay Q e o K L G' F')) ∧
      (∀ F', ResolvedLine Q e o K L F' → ∃ j,
        SectionOrder Q e o K j ∧ PowerSpace Q e o K j F' ∧
          ∀ l, PowerSpace Q e o K l F' → SameRow Q l j) ∧
      (∀ F' G', ResolvedLine Q e o K L F' → ResolvedLine Q e o K L G' →
        (SharedRay Q e o K L F' G' ↔
          (∃ j, PowerSpace Q e o K j F' ∧ PowerSpace Q e o K j G') ∧
          (FrameZeros Q e o F' ↔ FrameZeros Q e o G')) ∧
        (SharedRay Q e o K L F' G' ↔
          (∃ b, OperatorGain Q e o 𝓣 b F' ∧ OperatorGain Q e o 𝓣 b G') ∧
          (FrameZeros Q e o F' ↔ FrameZeros Q e o G'))) ∧
      (∃ H' F' A' B' D' U',
        (ResolvedLine Q e o K L H' ∧ PowerSpace Q e o K o H' ∧ ¬ FrameZeros Q e o H') ∧
        (ResolvedLine Q e o K L F' ∧ PowerSpace Q e o K e F' ∧ ¬ FrameZeros Q e o F') ∧
        (ResolvedLine Q e o K L A' ∧ PowerSpace Q e o K r A' ∧ ¬ FrameZeros Q e o A') ∧
        (ResolvedLine Q e o K L B' ∧ PowerSpace Q e o K r B' ∧ FrameZeros Q e o B') ∧
        (ResolvedLine Q e o K L D' ∧ PowerSpace Q e o K t D' ∧ ¬ FrameZeros Q e o D') ∧
        (ResolvedLine Q e o K L U' ∧ PowerSpace Q e o K t U' ∧ FrameZeros Q e o U') ∧
        (¬ SharedRay Q e o K L H' F') ∧
        (¬ SharedRay Q e o K L H' A') ∧
        (¬ SharedRay Q e o K L H' B') ∧
        (¬ SharedRay Q e o K L H' D') ∧
        (¬ SharedRay Q e o K L H' U') ∧
        (¬ SharedRay Q e o K L F' A') ∧
        (¬ SharedRay Q e o K L F' B') ∧
        (¬ SharedRay Q e o K L F' D') ∧
        (¬ SharedRay Q e o K L F' U') ∧
        (¬ SharedRay Q e o K L A' B') ∧
        (¬ SharedRay Q e o K L A' D') ∧
        (¬ SharedRay Q e o K L A' U') ∧
        (¬ SharedRay Q e o K L B' D') ∧
        (¬ SharedRay Q e o K L B' U') ∧
        (¬ SharedRay Q e o K L D' U') ∧
        ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
          (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
          (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
          (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
          (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S'))) ∧
      (∃ x H' F' G' A' B' C' D' U' V' W',
        let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
        PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
        (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
        hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
        hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
        SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
        SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
        (∃ R', TableAction K R' ∧ TableAction L R' ∧
          SectionMove R' H' H' ∧ SectionMove R' B' B' ∧
          SectionMove R' F' G' ∧ SectionMove R' G' F' ∧
          SectionMove R' A' C' ∧ SectionMove R' C' A' ∧
          SectionMove R' D' W' ∧ SectionMove R' W' D' ∧
          SectionMove R' U' V' ∧ SectionMove R' V' U') ∧
        ((¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧
          (¬ FrameZeros Q e o A') ∧ FrameZeros Q e o B' ∧
          (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U') ∧
        ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
          (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
          (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
          (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
          (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S'))) ∧
      (∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∀ F', ResolvedLine Q e o K L F' →
          ∃ G', ResolvedLine Q e o K L G' ∧ PartnerRead Q e o R' F' G' ∧
            SharedRay Q e o K L F' G' ∧
            (∀ S', SectionSpan Q e o (fun _ => True) K S' → PartnerRead Q e o R' F' S' →
              ∀ y b, G' y b ↔ S' y b)) ∧
      ∃ S', PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
        ¬ AdditiveZeros Q o S' ∧ ¬ FrameZeros Q e o S' ∧ ¬ ResolvedLine Q e o K L S' := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,result,_⟩ := (particle_orbit_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,t,k,H,𝓣,found⟩ := result
  exact ⟨X,Q,e,o,K,L,r,t,k,H,𝓣,ee,origin,solution,found⟩

#print axioms particle_orbit_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
