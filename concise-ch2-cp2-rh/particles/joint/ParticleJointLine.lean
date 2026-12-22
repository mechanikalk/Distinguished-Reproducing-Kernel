import ParticleJointAlign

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

/-- The whole fixed quadratic space is a single scalar line. Zero
    belongs as well, and every multiplier is determined by one live value. -/
theorem particle_joint_line (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (sh : SectionSpan Q e o (fun _ => True) K H') (zero : H' o o)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (keep : SectionMove R' H' H') :
    JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
    ∀ J', SectionSpan Q e o (fun _ => True) K J' →
      (JointMode Q e o K R' S' r r J' ↔ ∃ p, SectionRatio Q e o H' J' p) ∧
      ∀ a b, SectionRatio Q e o H' J' a → SectionRatio Q e o H' J' b → SameRow Q a b := by
  obtain ⟨base,grid,axis⟩ := particle_joint_align w kc lp two three four neg opp sh zero live ck dk back keep
  obtain ⟨x,u,hx,nz⟩ := live
  refine ⟨base,grid,?_⟩
  intro J' sj
  obtain ⟨v,jx⟩ := (particle_span w kc two three sj x).1
  refine ⟨⟨axis J',?_⟩,fun _ _ first second =>
    particle_action_cancel w nz (first x u v hx jx) (second x u v hx jx)⟩
  rintro ⟨p,ratio⟩
  have scaled := (particle_power_space w kc lp r).2.1.1 p H'
    (ad_axis w (ratio x u v hx jx)) base.1
  have eq : Equivalent (SectionScale Q e o p H') J' := by
    intro y z
    constructor
    · rintro ⟨a,ha,pa⟩
      obtain ⟨b,jb⟩ := (particle_span w kc two three sj y).1
      exact particle_section_rows w kc sj jb
        (am_congr w (ratio y a b ha jb) pa am_refl am_refl)
    intro jz
    obtain ⟨a,ha⟩ := (particle_span w kc two three sh y).1
    exact ⟨a,ha,ratio y a z ha jz⟩
  have inv := particle_factor_inverse w kc lp ck dk back
  refine ⟨(particle_power_space w kc lp r).2.2.1 _ _ scaled eq,
    ((particle_joint_peak w kc lp two three neg opp ck dk back inv).1 _ sj).mpr ?_⟩
  intro y z yz i
  constructor
  · intro jy
    obtain ⟨a,ha,pa⟩ := (eq y i).mpr jy
    exact (eq z i).mp ⟨a,(keep yz a).mp ha,pa⟩
  intro jz
  obtain ⟨a,ha,pa⟩ := (eq z i).mpr jz
  exact (eq y i).mp ⟨a,(keep yz a).mpr ha,pa⟩

#print axioms particle_joint_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
