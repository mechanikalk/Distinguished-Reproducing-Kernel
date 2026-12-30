import ParticleJointLow
import ParticleJointPower
import ParticleJointRead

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

/-- The former four scaling components can be resolved simultaneously
    without imposing a scalar response on the original reading. -/
theorem particle_joint_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' := by
  obtain ⟨A',B',G',H',sa,sb,sg,sh,pa,pb,pg,ph,_,sum,_⟩ :=
    (particle_direct_sum w kc two three).1 F' sf
  obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three ck dk back
  obtain ⟨square,cube⟩ := particle_joint_power w kc lp two three neg opp ck dk back inv
  obtain ⟨C',D',pc,pd,cd,gc,gd⟩ := square G' ⟨sg,pg⟩
  obtain ⟨U',V',pu,pv,uv,gu,gv⟩ := cube H' ⟨sh,ph⟩
  have a : PowerSpace Q e o K o A' := ⟨sa,pa⟩
  have b : PowerSpace Q e o K e B' := ⟨sb,pb⟩
  refine ⟨A',B',C',D',U',V',⟨a,zero _ a⟩,⟨b,one _ b⟩,
    ⟨pc,gc⟩,⟨pd,gd⟩,⟨pu,gu⟩,⟨pv,gv⟩,?_⟩
  have ac := particle_joint_add (Q:=Q) (A':=A') (B':=A') (fun _ _ => Iff.rfl) cd
  have bu := particle_joint_add (Q:=Q) (A':=B') (B':=B') (fun _ _ => Iff.rfl) uv
  intro x z
  have same := particle_joint_add (Q:=Q) ac bu x z
  exact ⟨fun fx => same.mp ((sum x z).mp fx),fun hx => (sum x z).mpr (same.mpr hx)⟩

#print axioms particle_joint_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
