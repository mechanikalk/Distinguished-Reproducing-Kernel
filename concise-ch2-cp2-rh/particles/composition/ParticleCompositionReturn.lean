import ParticleCompositionAll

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

/-- The direct quadratic values fail the additive product test.
    Holding the unit reading fixed in one factor gives a different
    question, with a unique additive extension on all attained positions. -/
theorem particle_composition_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t k g h d p n, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
      IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a n ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b n) ∧
      (∃ T', ReverseReading K L T' ∧ ∀ x y, T' x y → K x y e ∧ L x y e) ∧
      (∀ j i, Position Q e o K j i ↔
        ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
          SectionOrder Q e o K i ∧ AxisWeight Q e o K L i F') ∧
      (∀ i j m n F' G' H' u v,
        Position Q e o K i m → Position Q e o K j n →
        PowerSpace Q e o K i F' → PowerSpace Q e o K j G' →
        SectionSpan Q e o (fun _ => True) K H' → SectionProduct Q e o F' G' H' →
        AxisWeight Q e o K L m F' → AxisWeight Q e o K L n G' →
        IntrinsicSum Q i j u → IntrinsicSum Q m n v → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        Position Q e o K u v ∧ PowerSpace Q e o K u H' ∧ AxisWeight Q e o K L v H') ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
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
          ∀ Φ, ProductReading Q e o K L Φ →
            (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
              (Φ t e o ∧ ∀ a b, Φ e o a → Φ e e b → IntrinsicSum Q e a b)) ∧
            (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
              ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) ∧
            (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) →
            (Φ o o o ∧ Φ e o n ∧ Φ e e p ∧
            (∃ m v, IntrinsicSum Q n n m ∧ IntrinsicSum Q p p v ∧
              Φ r o m ∧ Φ r e d ∧ Φ r r v ∧ IntrinsicSum Q p m o ∧ IntrinsicSum Q n d o) ∧
            Φ t o g ∧ Φ t e o ∧ Φ t r e ∧ Φ t t r ∧
            (∀ j i, Position Q e o K j i →
              (Φ j i o ↔ (SameRow Q j o ∧ SameRow Q i o) ∨ (SameRow Q j t ∧ SameRow Q i e)))) ∧
            (∀ j i F', Position Q e o K j i → PowerSpace Q e o K j F' →
              AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
              ∃ m, Position Q e o K j m ∧ IntrinsicSum Q i m j ∧
                (∀ a b, Φ j i a → Φ j m b → ∀ c, IntrinsicSum Q a b c ↔ am_mul Q e o d j c) ∧
                ∀ T', ReverseReading K L T' → (∀ x y, T' x y → K x y e ∧ L x y e) →
                  ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o T' F' G' ∧
                    (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G') ∧
            (∀ i F', Position Q e o K t i → PowerSpace Q e o K t F' →
              AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
              (∀ z, Φ t i z ↔ IntrinsicSum Q e z i) ∧
              ((SameRow Q i o ∧ Φ t i g ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h) ∨
               (SameRow Q i e ∧ Φ t i o ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
               (SameRow Q i r ∧ Φ t i e ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u e) ∨
               (SameRow Q i t ∧ Φ t i r ∧ ∀ u, TraceGain Q e o R' S' F' u ↔ SameRow Q u h))))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,n,td,tp,tn,_,dn,diff,gap,sum,balance⟩ := particle_third_balance w two three neg
  refine ⟨r,t,k,g,h,d,p,n,two,three,four,neg,opp,td,tp,tn,gap,sum,
    particle_composition_obstruction w two diff,particle_reverse_exists w kc lp,
    particle_composition_positions w kc lp two three four,?_,sixth_pair w,?_⟩
  · intro _ _ _ _ _ _ _ _ _ pi pj sf sg sh prod wf wg ij mn live
    exact particle_composition_product w kc two three four pi pj sf sg sh prod wf wg ij mn live
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,
    particle_composition_all w kc lp two three four neg opp ph td tp tn dn gap balance⟩

#print axioms particle_composition_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
