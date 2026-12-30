import ParticleJointWitnesses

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

/-- All six sections use the same comparison symmetry and the same
    moved input. Each carries its scaling order, trace equation,
    resolved line and frame zero test along that symmetry. -/
theorem particle_joint_carry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (kt : TableAction K T') (lt : TableAction L T')
    (matching : ∀ F' G', SectionMove T' F' G' → ∀ p,
      TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' G' p)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    JointWitnesses Q e o r t g h K L U' V' := by
  obtain ⟨x,_,_,_,_,_,_,hh,hf,hb,ha,hd,hu,nh,nf,zb,na,nd,zu⟩ := grid
  obtain ⟨y,xy⟩ := kt.total x
  have carry : ∀ {j p} {F' : X → X → Prop},
      (JointMode Q e o K R' S' j p F' ∧ F' x e ∧ ResolvedLine Q e o K L F') →
      ∃ G', (JointMode Q e o K U' V' j p G' ∧ G' y e ∧ ResolvedLine Q e o K L G') ∧
        (FrameZeros Q e o F' ↔ FrameZeros Q e o G') := by
    rintro j p F' ⟨⟨pf,gain⟩,fx,line⟩
    obtain ⟨G',sg,move⟩ := section_image (B:=fun _ => True) kt (fun _ => Iff.rfl) pf.1
    have pg := (particle_power_space w kc lp j).2.2.2 T' F' G' kt lt pf move
    have ray := particle_orbit_motion w kc two three sg kt lt move
    exact ⟨G',⟨⟨pg,(matching F' G' move p).mp gain⟩,(move xy e).mp fx,
      particle_orbit_preserve w kc lp two three four line sg ray⟩,
      particle_orbit_zeros w kc lp two three pf.1 sg ray⟩
  obtain ⟨H',ih,zh⟩ := carry hh
  obtain ⟨F',if',zf⟩ := carry hf
  obtain ⟨B',ib,bz⟩ := carry hb
  obtain ⟨A',ia,za⟩ := carry ha
  obtain ⟨D',id',zd⟩ := carry hd
  obtain ⟨W',iu,uz⟩ := carry hu
  exact ⟨y,H',F',B',A',D',W',ih,if',ib,ia,id',iu,
    fun z => nh (zh.mpr z),fun z => nf (zf.mpr z),bz.mp zb,
    fun z => na (za.mpr z),fun z => nd (zd.mpr z),uz.mp zu⟩

#print axioms particle_joint_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
