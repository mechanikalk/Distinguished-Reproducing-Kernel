import ParticleJointOnly
import ParticleJointScalar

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

/-- Test a conjugate unit pair by the entire plane, one live linear
    reading, and the null comparison on the two tables. The three
    observations select the same phases before the case split. -/
theorem particle_joint_critical (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (star : am_star Q e o a b) (ab : am_mul Q e o a b e) :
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
        (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R) := by
  have ra := ad_axis w ab
  have rb := ad_axis w (am_reverse w ab)
  have phase : SixthPair Q e o a b ↔ Critical Q e o a := by
    constructor
    · exact fun ph => ⟨b,star,ph.2.1⟩
    rintro ⟨u,au,sum⟩
    exact ⟨rb,(ag_rows w am_refl (am_star_congr w au star am_refl) am_refl).mp sum,ab⟩
  obtain ⟨c,ac⟩ := (an_group w).reversible.onto a e
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  refine ⟨phase,⟨particle_joint_scalar_actions w kc lp,?_⟩,⟨?_,?_⟩,c,d,ac,cd,phase.trans ?_⟩
  · rintro ⟨_,_,sum⟩
    exact ⟨rb,sum e a b (am_one_right w ra) (am_one_right w rb),ab⟩
  · intro ph
    obtain ⟨ca,cb,back⟩ := particle_joint_scalar_actions w kc lp ph
    obtain ⟨F',sf,live,power⟩ := (particle_spectrum w kc two three (j:=e)).mpr (.inr (.inl am_refl))
    have pf : PowerSpace Q e o K e F' := ⟨sf,power⟩
    exact ⟨_,_,F',ca,cb,back,pf,live,particle_joint_scalar_linear w kc two three ph pf⟩
  · rintro ⟨R',S',F',ck,dk,back,pf,live,gain⟩
    have dual := particle_factor_reciprocal w (particle_factor_inverse w kc lp ck dk back) ab gain
    obtain ⟨p,sum⟩ := (an_group w).reversible.toProbeSum.total a b
    have jp : JointMode Q e o K R' S' e p F' := ⟨pf,particle_trace_gain_add w gain dual sum⟩
    have je : JointMode Q e o K R' S' e e F' :=
      ⟨pf,(particle_joint_low w kc lp two three ck dk back).2 F' pf⟩
    have pe := (particle_joint_indices w kc two three ck dk jp je live).2
    exact ⟨rb,(ag_rows w am_refl am_refl pe).mp sum,ab⟩
  constructor
  · intro line
    obtain ⟨I,F,l,index,_,graph⟩ := graph_line_witness w kc lp ra ac cd line
    exact ⟨X,I,F,_,index,graph⟩
  rintro ⟨_,_,_,_,index,graph⟩
  exact graph_null_line w kc lp ra ac cd index graph

#print axioms particle_joint_critical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
