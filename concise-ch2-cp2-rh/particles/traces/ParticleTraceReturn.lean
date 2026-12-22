import ParticleTraceAll
import ParticleTraceRealize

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

/-- With exactly the polar input, the same three measures the phase
    gap, counts projection positions, and recovers the mixed square. -/
theorem particle_trace_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ r t s g h,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ am_mul Q e o t t s ∧
      (∀ i j, ProjectionCensus Q e o r i j ↔ SameRow Q i t ∧ SameRow Q j s) ∧
      (∀ c, ReportRectangle Q e o r r c ↔ SameRow Q c s) ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      ((¬ SameRow Q r g) ∧ (¬ SameRow Q h e) ∧ (¬ SameRow Q r h) ∧
        (¬ SameRow Q r e) ∧ (¬ SameRow Q g h) ∧ (¬ SameRow Q g e)) ∧
      (∀ R' S', TableAction K R' → TableAction K S' →
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
        (∀ x y, R' x y ↔ S' y x) ∧
        (∀ F' p, TraceGain Q e o R' S' F' p ↔ TraceGain Q e o S' R' F' p) ∧
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          (∀ p, TraceGain Q e o R' S' F' p → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
            (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
          ∃ A' B' C' D', TraceParts Q e o r g h K R' S' F' A' B' C' D' ∧
            ∀ U' V' W' Z', TraceParts Q e o r g h K R' S' F' U' V' W' Z' →
              Equivalent A' U' ∧ Equivalent B' V' ∧ Equivalent C' W' ∧ Equivalent D' Z') ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧ (¬ SameRow Q a b) ∧
        (∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          ∃ R' S', SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧
            TableAction L R' ∧ TableAction L S' ∧ (¬ Equivalent R' S') ∧
            (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
            (∀ x y, R' x y ↔ S' y x) ∧
            MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
            MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
            (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
            TraceGain Q e o R' S' H' r ∧ TraceGain Q e o R' S' F' e ∧ TraceGain Q e o R' S' G' e ∧
            TraceGain Q e o R' S' A' g ∧ TraceGain Q e o R' S' B' r ∧ TraceGain Q e o R' S' C' g ∧
            TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧ TraceGain Q e o R' S' V' e ∧
            TraceGain Q e o R' S' W' h ∧
            MotionGain Q e o R' D' g ∧ MotionGain Q e o S' D' g ∧
            MotionGain Q e o R' W' g ∧ MotionGain Q e o S' W' g ∧
            D' e e ∧ W' e o ∧ (∃ v, D' v o ∧ W' v e) ∧
            (¬ ∃ p, SectionRatio Q e o D' W' p) ∧ (¬ ∃ p, SectionRatio Q e o W' D' p) ∧
            (∀ p, (∃ J', SectionSpan Q e o (fun _ => True) K J' ∧
              (∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧ TraceGain Q e o R' S' J' p) ↔
              (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
            let J' := SectionAdd Q A' B'
            PowerSpace Q e o K r J' ∧ J' e e ∧ (¬ ResolvedLine Q e o K L J') ∧
            (¬ ∃ p, TraceGain Q e o R' S' J' p) ∧
            ∀ x y z i j k d v, R' x y → S' x z → J' x i → J' y j → J' z k →
              IntrinsicSum Q j k d → IntrinsicSum Q i d v → ∀ b, B' x b ↔ am_mul Q e o t b v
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
  have ct := rc_succ (rc_succ (count_one w) two) three
  have cr := rc_succ (count_one w) two
  obtain ⟨s,tt,_⟩ := am_total w (am_star_axis w (rc_self w ct)) t
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  refine ⟨r,t,s,g,h,two,three,tt,
    (fun _ _ => thermal_census_shape w cr (an_swap w three) tt),
    (fun _ => particle_rectangle w cr cr three three tt),neg,opp,
    particle_trace_distinct w two three neg opp,
    particle_trace_all w kc lp two three neg opp,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨star,ca,cb,diff,_⟩ := particle_factor_six w ph
  obtain ⟨d,bd,norm,_⟩ := particle_factor_gap w kc lp two three ph
  exact ⟨star,ca,cb,diff,⟨d,bd,norm⟩,particle_trace_realize w kc lp two three neg opp ph⟩

#print axioms particle_trace_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
