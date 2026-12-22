import ParticleJointScalar
import ParticleJointEigen
import ParticleJointProduct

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

/-- If both marked linear readings have the second phase, it acts
    on the entire plane. Otherwise a live first-phase reading exists. -/
theorem particle_joint_branch (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    Equivalent R' (am_mul Q e o b) ∨
    ∃ F', PowerSpace Q e o K e F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' F' a := by
  obtain ⟨_,F',G',pair,_,_,_,_,pf,_,pg,_⟩ := particle_line_basis w kc lp two three
  rcases particle_joint_eigen w kc lp two three ph ck dk back inv pf with fr|found
  · rcases particle_joint_eigen w kc lp two three ph ck dk back inv pg with gr|found
    · have rev := sixth_reverse w ph
      have cb := (particle_joint_scalar_actions w kc lp rev).1
      exact .inl (particle_factor_unique w kc lp pair ck cb fr gr
        (particle_joint_scalar_linear w kc two three rev pf)
        (particle_joint_scalar_linear w kc two three rev pg) am_refl am_refl)
    exact .inr found
  exact .inr found

/-- A complementary pair is either scalar or it supplies both live
    eigen-readings. Their nonblank product is fixed without specifying
    any frame or reference section to be preserved. -/
theorem particle_joint_alternative (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    (Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ ∃ H', PowerSpace Q e o K r H' ∧ H' o o ∧
      (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧ SectionMove R' H' H' := by
  have inv := particle_factor_inverse w kc lp ck dk back
  rcases particle_joint_branch w kc lp two three ph ck dk back inv with eq|⟨F',pf,lf,fr⟩
  · exact .inl (.inr eq)
  rcases particle_joint_branch w kc lp two three (sixth_reverse w ph) ck dk back inv with eq|⟨G',pg,lg,gr⟩
  · exact .inl (.inl eq)
  exact .inr (particle_joint_product w kc two three ph pf pg lf lg fr gr)

#print axioms particle_joint_branch
#print axioms particle_joint_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
