import ParticleJointSplit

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

/-- A single nonzero output detects both labels, allowing different
    representatives in the two tests. -/
theorem particle_joint_indices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (jm : JointMode Q e o K R' S' j p F') (other : JointMode Q e o K R' S' n q F')
    (live : (∃ x z, F' x z ∧ ¬ SameRow Q z o)) :
    SameRow Q j n ∧ SameRow Q p q := by
  obtain ⟨x,a,ax,nz⟩ := live
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨b,by'⟩ := (particle_span w kc two three jm.1.1 y).1
  obtain ⟨c,cz⟩ := (particle_span w kc two three jm.1.1 z).1
  obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  exact ⟨particle_order_separate w kc two three jm.1 other.1 ax nz,
    particle_action_cancel w nz (jm.2 x y z a b c d xy xz ax by' cz bc)
      (other.2 x y z a b c d xy xz ax by' cz bc)⟩

theorem particle_joint_row (w : rw_marked Q e o f M D₀ P)
    (jm : JointMode Q e o K R' S' n q F') (jn : SameRow Q j n) (pq : SameRow Q p q) :
    JointMode Q e o K R' S' j p F' :=
  ⟨⟨jm.1.1,particle_power_rows w jm.1.2 (am_rev jn)⟩,particle_trace_row w jm.2 pq⟩

/-- Only six pairs survive the two measurements on a live section.
    No definite-axis hypothesis enters this argument. -/
theorem particle_joint_only (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (jm : JointMode Q e o K R' S' j p F') (live : (∃ x z, F' x z ∧ ¬ SameRow Q z o)) :
    (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
      (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
      (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)) := by
  have order : SectionOrder Q e o K j := ⟨F',jm.1.1,live,jm.1.2⟩
  have convert : ∀ i, SameRow Q j i → PowerSpace Q e o K i F' :=
    fun _ ji => ⟨jm.1.1,particle_power_rows w jm.1.2 ji⟩
  obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three ck dk back
  obtain ⟨square,cube⟩ := particle_joint_power w kc lp two three neg opp ck dk back inv
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · have po := convert o jo
    exact .inl ⟨jo,(particle_joint_indices w kc two three ck dk jm ⟨po,zero _ po⟩ live).2⟩
  · have pe := convert e je
    exact .inr (.inl ⟨je,(particle_joint_indices w kc two three ck dk jm ⟨pe,one _ pe⟩ live).2⟩)
  · obtain ⟨_,_,pa,pb,eq,ga,gb⟩ := square F' (convert r jr)
    obtain ⟨x,z,fx,nz⟩ := live
    exact .inr (.inr (.inl ⟨jr,particle_trace_choice w kc two three ck dk rg jm.1.1
      pa.1 pb.1 eq ga gb jm.2 fx nz⟩))
  obtain ⟨_,_,pa,pb,eq,ga,gb⟩ := cube F' (convert t jt)
  obtain ⟨x,z,fx,nz⟩ := live
  exact .inr (.inr (.inr ⟨jt,particle_trace_choice w kc two three ck dk he jm.1.1
    pa.1 pb.1 eq ga gb jm.2 fx nz⟩))

#print axioms particle_joint_indices
#print axioms particle_joint_row
#print axioms particle_joint_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
