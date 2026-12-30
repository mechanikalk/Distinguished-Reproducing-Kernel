import ParticleFactorCases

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

/-- Test the stabilizer of a compact reading using complementary
    motions of the original table. Recover the factors, both motions
    and their critical phases from the locked input. -/
theorem particle_factor_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t s,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ am_mul Q e o t t s ∧
      (∀ i j, ProjectionCensus Q e o r i j ↔ SameRow Q i t ∧ SameRow Q j s) ∧
      (∀ c, ReportRectangle Q e o r r c ↔ SameRow Q c s) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      (∀ a b, SixthPair Q e o a b →
        am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧ (¬ SameRow Q a b) ∧
        (∀ c d, SixthPair Q e o c d →
          (SameRow Q c a ∧ SameRow Q d b) ∨ (SameRow Q c b ∧ SameRow Q d a)) ∧
        ∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t ∧
          (∃ k q s z y, IntrinsicSum Q e t k ∧ hs_read Q e o true e d e o q s ∧
            IntrinsicSum Q q s e ∧ am_mul Q e o k s e ∧ am_mul Q e o k q t ∧
            K d d z ∧ rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z) ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R) ∧
      (∀ H' R', SplitMotion Q K H' R' →
        ∀ x y z i j l m, R' x y → R' y z → R' z i → R' i j → R' j l → R' l m →
          IntrinsicSum Q x i o ∧ SameRow Q x m ∧
            ((¬ SameRow Q x o) → (¬ SameRow Q x y) ∧ (¬ SameRow Q x z) ∧
              (¬ SameRow Q x i) ∧ (¬ SameRow Q x j) ∧ ¬ SameRow Q x l)) ∧
      (∃ F' G' U' A' B' C', PairResolution Q e o F' G' ∧
        (∃ V', PairResolution Q e o U' V') ∧
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
        ResolvedLine Q e o K L A' ∧ ResolvedLine Q e o K L B' ∧ (¬ ResolvedLine Q e o K L C') ∧
        (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧ (¬ ∃ a, SectionRatio Q e o F' U' a) ∧
        (¬ ∃ R', SplitMotion Q K A' R') ∧ (∃ R', SplitMotion Q K B' R') ∧ ¬ ∃ R', SplitMotion Q K C' R') ∧
      (∀ F' G', (∃ A', PairResolution Q e o F' A') → (∃ B', PairResolution Q e o G' B') →
        ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
          (∀ T', SectionSpan Q e o (fun _ => True) K T' → SectionProduct Q e o F' G' T' → Equivalent H' T') ∧
          ((∃ R', SplitMotion Q K H' R') ↔ PairResolution Q e o F' G') ∧
          ((∃ R', SplitMotion Q K H' R') ↔ DiagonalPair Q e o F' G') ∧
          ∀ A' B', (∃ C', PairResolution Q e o A' C') → (∃ D', PairResolution Q e o B' D') →
            (SectionProduct Q e o A' B' H' ↔
              (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
                SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
              (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
                SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b))) ∧
      (∀ F' G' H', PairResolution Q e o F' G' → SectionSpan Q e o (fun _ => True) K H' →
        SectionProduct Q e o F' G' H' →
        (∀ a b, SixthPair Q e o a b →
          ∃ R' S', SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧
            TableAction L R' ∧ TableAction L S' ∧
            (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
            (∀ x y, R' x y ↔ S' y x) ∧ (¬ Equivalent R' S') ∧
            MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
            MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
            ∀ T', SplitMotion Q K H' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
        ∀ a b, am_star Q e o a b → am_mul Q e o a b e →
          ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ Critical Q e o a) ∧
            (Critical Q e o a ↔ SixthPair Q e o a b) ∧
            ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
              ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
                  (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ H', PowerSpace Q e o K r H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        ∃ F' G' T' a, (∃ A', PairResolution Q e o F' A') ∧ (∃ B', PairResolution Q e o G' B') ∧
          PowerSpace Q e o K r T' ∧ SectionProduct Q e o F' G' T' ∧
          (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' → H' o o → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L H') ∧
        ((∃ R', SplitMotion Q K H' R') ↔ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H') ∧
        ((∃ R', SplitMotion Q K H' R') ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
            PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
            AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H')) ∧
      ∀ H', SectionSpan Q e o (fun _ => True) K H' →
        ∃ c J', H' o c ∧ SectionSpan Q e o (fun _ => True) K J' ∧ J' o o ∧
          (∀ x y z, J' x y → H' x z → IntrinsicSum Q c y z) ∧
          (∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K J' R') ∧
          ((∃ x z, H' x z ∧ ¬ SameRow Q z c) ↔ ∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧
          ((∀ x z, H' x z → SameRow Q z c) → ∃ R', SplitMotion Q K H' R') ∧
          ((∃ x z, H' x z ∧ ¬ SameRow Q z c) →
            ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L J') ∧
            ((∃ R', SplitMotion Q K H' R') ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
              SectionProduct Q e o F' G' T' ∧ (¬ SameRow Q a o) ∧ SectionRatio Q e o J' T' a) ∧
            ((∃ R', SplitMotion Q K H' R') → ∃ R' S',
              SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧ (¬ Equivalent R' S') ∧
              (∀ x y, R' x y ↔ S' y x) ∧
              ∀ Z', SplitMotion Q K H' Z' → Equivalent Z' R' ∨ Equivalent Z' S'))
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
  have ct := rc_succ (rc_succ (count_one w) two) three
  have cr := rc_succ (count_one w) two
  obtain ⟨s,tt,_⟩ := am_total w (am_star_axis w (rc_self w ct)) t
  refine ⟨r,t,s,two,three,tt,
    (fun _ _ => thermal_census_shape w cr (an_swap w three) tt),
    (fun _ => particle_rectangle w cr cr three three tt),sixth_pair w,?_,
    (fun _ _ => particle_factor_period w kc lp two three),
    particle_factor_examples w kc lp two three four,
    (fun _ _ => particle_factor_cases w kc lp two three),?_,
    (fun _ => particle_factor_all w kc lp two three),
    (fun _ => particle_factor_agreement w kc lp two three four),
    (fun _ => particle_factor_variable w kc lp two three four)⟩
  · intro a b pair
    obtain ⟨star,ca,cb,diff,all⟩ := particle_factor_six w pair
    exact ⟨star,ca,cb,diff,all,particle_factor_gap w kc lp two three pair⟩
  intro F' G' H' pair sh prod
  exact ⟨fun _ _ => particle_factor_complete w kc lp two three pair sh prod,
    fun _ _ => particle_factor_critical w kc lp two three pair sh prod⟩

#print axioms particle_factor_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
