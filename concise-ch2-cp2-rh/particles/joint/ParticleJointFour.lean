import ParticleJointScalar
import ParticleJointOnly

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

/-- In the scalar case a single response survives at each order.
    Every order occurs in the same model. -/
theorem particle_joint_four (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (eq : Equivalent R' (am_mul Q e o a)) :
    Equivalent S' (am_mul Q e o b) ∧
    (¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
    ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
      (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
      (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h) := by
  obtain ⟨rev,square,cube⟩ := particle_joint_scalar w kc lp two three neg opp ph ck dk back eq
  obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three ck dk back
  have classify : ∀ {n q}, (∀ F', PowerSpace Q e o K n F' → TraceGain Q e o R' S' F' q) →
      ∀ {F' j p}, JointMode Q e o K R' S' j p F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
        SameRow Q j n → SameRow Q p q := by
    intro n q gain F' j p jm live jn
    have pn : PowerSpace Q e o K n F' := ⟨jm.1.1,particle_power_rows w jm.1.2 jn⟩
    exact (particle_joint_indices w kc two three ck dk jm ⟨pn,gain F' pn⟩ live).2
  refine ⟨rev,?_,?_⟩
  · rintro ⟨F',x,z,jm,fx,nz⟩
    exact (particle_trace_distinct w two three neg opp).1
      (classify square jm ⟨x,z,fx,nz⟩ am_refl)
  intro j p
  constructor
  · rintro ⟨F',x,z,jm,fx,nz⟩
    have live : (∃ x z, F' x z ∧ ¬ SameRow Q z o) := ⟨x,z,fx,nz⟩
    have ord : SectionOrder Q e o K j := ⟨F',jm.1.1,live,jm.1.2⟩
    rcases (particle_spectrum w kc two three).mp ord with jo|je|jr|jt
    · exact .inl ⟨jo,classify zero jm live jo⟩
    · exact .inr (.inl ⟨je,classify one jm live je⟩)
    · exact .inr (.inr (.inl ⟨jr,classify square jm live jr⟩))
    exact .inr (.inr (.inr ⟨jt,classify cube jm live jt⟩))
  have realize : ∀ {n q}, SectionOrder Q e o K n →
      (∀ F', PowerSpace Q e o K n F' → TraceGain Q e o R' S' F' q) →
      SameRow Q j n → SameRow Q p q → LiveFamily Q o (JointMode Q e o K R' S' j p) := by
    rintro n q ⟨F',sf,⟨x,z,fx,nz⟩,law⟩ gain jn pq
    have pn : PowerSpace Q e o K n F' := ⟨sf,law⟩
    exact ⟨F',x,z,particle_joint_row w ⟨pn,gain _ pn⟩ jn pq,fx,nz⟩
  intro entry
  rcases entry with ⟨jo,pr⟩|⟨je,pe⟩|⟨jr,pg⟩|⟨jt,ph'⟩
  · exact realize ((particle_spectrum w kc two three).mpr (.inl am_refl)) zero jo pr
  · exact realize ((particle_spectrum w kc two three).mpr (.inr (.inl am_refl))) one je pe
  · exact realize ((particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))) square jr pg
  exact realize ((particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))) cube jt ph'

#print axioms particle_joint_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
