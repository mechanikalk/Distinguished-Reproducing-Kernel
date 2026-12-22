import ParticleJointWitnesses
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

/-- Once the common witnesses have been produced, they give the
    reverse implication as well as a single locus of realization. -/
theorem particle_joint_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
      (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
      (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
      (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)) := by
  intro j p
  constructor
  · rintro ⟨F',x,z,jm,fx,live⟩
    exact particle_joint_only w kc lp two three neg opp ck dk back inv jm ⟨x,z,fx,live⟩
  obtain ⟨x,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,_⟩ := grid
  intro entry
  rcases entry with ⟨jo,pr⟩|⟨je,pe⟩|⟨jr,pr|pg⟩|⟨jt,ph|pe⟩
  · exact ⟨H',x,e,particle_joint_row w hh.1 jo pr,hh.2.1,am_one_live w⟩
  · exact ⟨F',x,e,particle_joint_row w hf.1 je pe,hf.2.1,am_one_live w⟩
  · exact ⟨B',x,e,particle_joint_row w hb.1 jr pr,hb.2.1,am_one_live w⟩
  · exact ⟨A',x,e,particle_joint_row w ha.1 jr pg,ha.2.1,am_one_live w⟩
  · exact ⟨D',x,e,particle_joint_row w hd.1 jt ph,hd.2.1,am_one_live w⟩
  exact ⟨U',x,e,particle_joint_row w hu.1 jt pe,hu.2.1,am_one_live w⟩

#print axioms particle_joint_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
