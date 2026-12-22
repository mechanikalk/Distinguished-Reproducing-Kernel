import ParticleJointAll
import ParticleJointCover
import ParticleJointCensus
import ParticleJointCritical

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

/-- Both branches are realized at every unit. Every complementary
    pair is classified, including the case with no fixed variable state. -/
theorem particle_joint_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t g h,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      ((¬ SameRow Q r g) ∧ (¬ SameRow Q h e) ∧ (¬ SameRow Q r h) ∧
        (¬ SameRow Q r e) ∧ (¬ SameRow Q g h) ∧ (¬ SameRow Q g e)) ∧
      (∀ R' S' F' j p, JointMode Q e o K R' S' j p F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
        SharedAtom Q e o K L (PowerSpace Q e o K j) ∧
          (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 F' → ∀ G', 𝒮 G' ↔ PowerSpace Q e o K j G') ∧
          ∃ m c, IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
            (∀ a b, SectorCensus Q e o (PowerSpace Q e o K j) a b ↔
              SameRow Q a m ∧ SameRow Q b c) ∧
            ∀ a b, ProjectionCensus Q e o j a b ↔ SameRow Q a m ∧ SameRow Q b c) ∧
      (∀ R' S', JointWitnesses Q e o r t g h K L R' S' →
        (∃ x H' F' B' A' D' U',
          let hit := fun j p J' => JointMode Q e o K R' S' j p J' ∧ J' x e ∧ ResolvedLine Q e o K L J'
          hit o r H' ∧ hit e e F' ∧ hit r r B' ∧ hit r g A' ∧ hit t h D' ∧ hit t e U' ∧
          (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧ FrameZeros Q e o B' ∧
          (¬ FrameZeros Q e o A') ∧ (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U' ∧
          (¬ SharedRay Q e o K L H' F') ∧ (¬ SharedRay Q e o K L H' B') ∧
          (¬ SharedRay Q e o K L H' A') ∧ (¬ SharedRay Q e o K L H' D') ∧
          (¬ SharedRay Q e o K L H' U') ∧ (¬ SharedRay Q e o K L F' B') ∧
          (¬ SharedRay Q e o K L F' A') ∧ (¬ SharedRay Q e o K L F' D') ∧
          (¬ SharedRay Q e o K L F' U') ∧ (¬ SharedRay Q e o K L B' A') ∧
          (¬ SharedRay Q e o K L B' D') ∧ (¬ SharedRay Q e o K L B' U') ∧
          (¬ SharedRay Q e o K L A' D') ∧ (¬ SharedRay Q e o K L A' U') ∧
          (¬ SharedRay Q e o K L D' U') ∧
          ∀ J', ResolvedLine Q e o K L J' →
            SharedRay Q e o K L H' J' ∨ SharedRay Q e o K L F' J' ∨
            SharedRay Q e o K L B' J' ∨ SharedRay Q e o K L A' J' ∨
            SharedRay Q e o K L D' J' ∨ SharedRay Q e o K L U' J') ∧
        (∀ J', ResolvedLine Q e o K L J' → ∃ F' j p, JointMode Q e o K R' S' j p F' ∧
          ResolvedLine Q e o K L F' ∧ SharedRay Q e o K L F' J')) ∧
      (∀ a b, am_star Q e o a b → am_mul Q e o a b e →
        (SixthPair Q e o a b ↔ Critical Q e o a) ∧
        (SixthPair Q e o a b ↔
          TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
          ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x) ∧
        (SixthPair Q e o a b ↔
          ∃ R' S' F', TableAction K R' ∧ TableAction K S' ∧
            (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
            PowerSpace Q e o K e F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' F' a) ∧
        ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
          (SixthPair Q e o a b ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧ (¬ SameRow Q a b) ∧
        (∀ c d, SixthPair Q e o c d →
          (SameRow Q c a ∧ SameRow Q d b) ∨ (SameRow Q c b ∧ SameRow Q d a)) ∧
        (∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t) ∧
        (TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
          ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x) ∧
        (∃ H' R' S', PowerSpace Q e o K r H' ∧ H' o o ∧ ResolvedLine Q e o K L H' ∧
          FrameZeros Q e o H' ∧ TableAction K R' ∧ TableAction K S' ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ SectionMove R' H' H' ∧
          JointWitnesses Q e o r t g h K L R' S' ∧
          (∀ J', JointMode Q e o K R' S' r r J' → ∃ p, SectionRatio Q e o H' J' p)) ∧
        ∀ R' S', TableAction K R' → TableAction K S' →
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
          (((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
            ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ↔ ¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
            ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
                (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
                (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) ∧
            (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
               (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') ∧
            (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ JointWitnesses Q e o r t g h K L R' S') ∧
            (LiveFamily Q o (JointMode Q e o K R' S' r r) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
                (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
                (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
                (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)))) ∧
          (∀ F', SectionSpan Q e o (fun _ => True) K F' →
              ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' ∧
                ∀ G' H' I' J' W' Z', JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z' →
                  Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
                  Equivalent U' W' ∧ Equivalent V' Z') ∧
          (∀ U' V', TableAction K U' → TableAction K V' →
            (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) →
            ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
              (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
            ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
              ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F')) ∧
          (∀ H', SectionSpan Q e o (fun _ => True) K H' → H' o o →
            (∃ x z, H' x z ∧ ¬ SameRow Q z o) → SectionMove R' H' H' →
            JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
            ∀ J', SectionSpan Q e o (fun _ => True) K J' →
              (JointMode Q e o K R' S' r r J' ↔ ∃ p, SectionRatio Q e o H' J' p) ∧
              ∀ a b, SectionRatio Q e o H' J' a → SectionRatio Q e o H' J' b → SameRow Q a b) ∧
          (∀ F', SectionSpan Q e o (fun _ => True) K F' →
            (TraceGain Q e o R' S' F' r ↔ SectionMove R' F' F')) ∧
          ∀ F', SectionSpan Q e o (fun _ => True) K F' →
            (TraceGain Q e o R' S' F' h ↔ MotionGain Q e o R' F' g)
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
  refine ⟨r,t,g,h,two,three,neg,opp,particle_trace_distinct w two three neg opp,?_,?_,
    (fun _ _ star ab => particle_joint_critical w kc lp two three star ab),sixth_pair w,?_⟩
  · intro R' S' F' j p jm live
    exact particle_joint_census w kc lp two three four jm live
  · intro R' S' grid
    exact ⟨particle_joint_distinct w kc lp two three four grid,
      particle_joint_cover w kc lp two three four grid⟩
  intro a b ph
  obtain ⟨star,ca,cb,diff,only⟩ := particle_factor_six w ph
  obtain ⟨d,bd,norm,_⟩ := particle_factor_gap w kc lp two three ph
  exact ⟨star,ca,cb,diff,only,⟨d,bd,norm⟩,particle_joint_scalar_actions w kc lp ph,
    particle_joint_reference w kc lp two three four neg opp ph,
    fun _ _ ck dk back => particle_joint_all w kc lp two three four neg opp ph ck dk back⟩

#print axioms particle_joint_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
