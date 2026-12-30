import ParticleThirdReturn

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

/-- On a fixed order and transverse weight, the trace gain of one
    live representative transfers to every section. This also covers
    a blank target because the ratio is never cancelled. -/
theorem particle_composition_trace (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ord : SectionOrder Q e o K j) (idx : SectionOrder Q e o K i)
    (sf : PowerSpace Q e o K j F') (wf : AxisWeight Q e o K L i F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (sg : PowerSpace Q e o K j G') (wg : AxisWeight Q e o K L i G')
    (gain : TraceGain Q e o R' S' F' p) : TraceGain Q e o R' S' G' p := by
  obtain ⟨l,ratio,_⟩ := particle_line_ratio w kc lp two three four ord sf sg live idx wf wg
  intro x y z a b c d xy xz gx gy gz bc
  obtain ⟨u,fx⟩ := (particle_span w kc two three sf.1 x).1
  obtain ⟨v,fy⟩ := (particle_span w kc two three sf.1 y).1
  obtain ⟨s,fz⟩ := (particle_span w kc two three sf.1 z).1
  obtain ⟨h,vs⟩ := (an_group w).reversible.toProbeSum.total v s
  have ld := particle_merge w vs (ratio y v b fy gy) (ratio z s c fz gz) bc
  exact raq_cross w (ratio x u a fx gx) (gain x y z u v s h xy xz fx fy fz vs) ld

#print axioms particle_composition_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
