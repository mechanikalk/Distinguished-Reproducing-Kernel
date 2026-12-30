import ParticleTraceRead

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

/-- Close the compact span under the recovered difference, retaining
    both the graph equality and the comparison at any representatives. -/
theorem particle_trace_subtract (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A') :
    ∃ B', SectionSpan Q e o (fun _ => True) K B' ∧
      Equivalent F' (SectionAdd Q A' B') ∧
      ∀ x a b u, A' x a → B' x b → F' x u → IntrinsicSum Q a b u := by
  let B' := SectionAdd Q (SectionScale Q e o g A') F'
  have sb : SectionSpan Q e o (fun _ => True) K B' := fun W col mul add eq =>
    add _ _ (mul _ _ (an_axis w neg).1 (sa W col mul add eq)) (sf W col mul add eq)
  have law := an_group w
  have get : ∀ x a u, A' x a → F' x u → ∃ b, B' x b ∧ IntrinsicSum Q a b u := by
    intro x a u ax fx
    obtain ⟨n,an'⟩ := law.reversible.onto a o
    obtain ⟨b,nu⟩ := law.reversible.toProbeSum.total n u
    exact ⟨b,⟨n,u,⟨a,ax,(an_left w neg).mpr an'⟩,fx,nu⟩,
      az_rotate w an' nu (law.reversible.toProbeSum.zero (ra_origin w) u).1⟩
  have read : ∀ x a b u, A' x a → B' x b → F' x u → IntrinsicSum Q a b u := by
    intro x a b u ax bx fx
    obtain ⟨c,cx,ac⟩ := get x a u ax fx
    exact (ag_rows w am_refl (particle_section_single w kc two three sb cx bx) am_refl).mp ac
  refine ⟨B',sb,?_,read⟩
  intro x u
  constructor
  · intro fx
    obtain ⟨a,ax⟩ := (particle_span w kc two three sa x).1
    obtain ⟨b,bx,ab⟩ := get x a u ax fx
    exact ⟨a,b,ax,bx,ab⟩
  intro added
  obtain ⟨a,b,ax,bx,ab⟩ := added
  obtain ⟨v,fv⟩ := (particle_span w kc two three sf x).1
  exact particle_section_rows w kc sf fv (law.single (read x a b v ax bx fv) ab)

#print axioms particle_trace_subtract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
