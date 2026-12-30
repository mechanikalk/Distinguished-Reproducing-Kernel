import ParticleTraceReturn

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

/-- Compare an arbitrary scaling order and two-motion response on
    the very same graph. There are no designated values or axes. -/
def JointMode (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (R' S' : X → X → Prop) (j p : X) (F' : X → X → Prop) : Prop :=
  PowerSpace Q e o K j F' ∧ TraceGain Q e o R' S' F' p

/-- Record a proposed sum. Only the six equations and graph equality
    are tested. No particular construction of any component is required. -/
def JointParts (Q : X → X → Prop) (e o r t g h : X) (K : X → X → X → Prop)
    (R' S' F' A' B' C' D' U' V' : X → X → Prop) : Prop :=
  JointMode Q e o K R' S' o r A' ∧ JointMode Q e o K R' S' e e B' ∧
  JointMode Q e o K R' S' r r C' ∧ JointMode Q e o K R' S' r g D' ∧
  JointMode Q e o K R' S' t h U' ∧ JointMode Q e o K R' S' t e V' ∧
  Equivalent F' (SectionAdd Q (SectionAdd Q A' (SectionAdd Q C' D'))
    (SectionAdd Q B' (SectionAdd Q U' V')))

theorem particle_joint_add
    (ab : Equivalent A' B') (cd : Equivalent C' D') :
    Equivalent (SectionAdd Q A' C') (SectionAdd Q B' D') := by
  intro x z
  constructor
  · rintro ⟨a,b,ax,cx,sum⟩
    exact ⟨a,b,(ab x a).mp ax,(cd x b).mp cx,sum⟩
  rintro ⟨a,b,bx,dx,sum⟩
  exact ⟨a,b,(ab x a).mpr bx,(cd x b).mpr dx,sum⟩

#print axioms JointMode
#print axioms JointParts
#print axioms particle_joint_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
