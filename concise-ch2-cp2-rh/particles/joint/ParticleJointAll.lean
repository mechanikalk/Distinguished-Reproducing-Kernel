import ParticleJointUnique
import ParticleJointCases
import ParticleJointRecover
import ParticleJointLine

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

/-- The inventory, decomposition and reconstruction apply to a
    complementary pair before choosing any reference reading. -/
theorem particle_joint_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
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
      (TraceGain Q e o R' S' F' h ↔ MotionGain Q e o R' F' g) := by
  have inv := particle_factor_inverse w kc lp ck dk back
  refine ⟨particle_joint_cases w kc lp two three four neg opp ph ck dk back,
    particle_joint_decompose w kc lp two three neg opp ck dk back inv,
    (fun _ _ cu dv next => particle_joint_recover w kc lp two three four neg opp ph
      ck dk back cu dv next),?_,particle_joint_peak w kc lp two three neg opp ck dk back inv⟩
  intro H' sh zero live keep
  exact particle_joint_line w kc lp two three four neg opp sh zero live ck dk back keep

#print axioms particle_joint_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
