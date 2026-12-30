import ParticleTraceStep
import ParticleTraceSubtract
import ParticleTraceResidual
import ParticleTraceLines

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

/-- A signed section is an exact sum of a common motion response and
    a remainder. The response of the remainder follows by cancellation. -/
theorem particle_trace_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (neg : IntrinsicSum Q e g o) (sq : am_mul Q e o d d e)
    (ds : IntrinsicSum Q d s o) (twice : IntrinsicSum Q d d k)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (par : SectionGain Q e o F' g d) :
    ∃ A' B', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      Equivalent F' (SectionAdd Q A' B') ∧
      TraceGain Q e o R' S' A' k ∧ TraceGain Q e o R' S' B' s := by
  obtain ⟨A',sa,avg⟩ := particle_trace_average w kc two three ck dk sq sf
  obtain ⟨ar,az⟩ := particle_trace_move w kc two three ck dk back inv neg sq sf par avg
  have ga := particle_trace_gain_add w ar az twice
  obtain ⟨B',sb,eq,read⟩ := particle_trace_subtract w kc two three neg sf sa
  refine ⟨A',B',sa,sb,eq,ga,?_⟩
  intro x y z b i j m xy xz bx bi bj ij
  obtain ⟨X₁,fx⟩ := (particle_span w kc two three sf x).1
  obtain ⟨Y,fy⟩ := (particle_span w kc two three sf y).1
  obtain ⟨Z,fz⟩ := (particle_span w kc two three sf z).1
  obtain ⟨a,ax⟩ := (particle_span w kc two three sa x).1
  obtain ⟨p,ay⟩ := (particle_span w kc two three sa y).1
  obtain ⟨q,aq⟩ := (particle_span w kc two three sa z).1
  obtain ⟨l,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨_,_,_,_,fa,yz,uv,da,tj⟩ := avg x y z X₁ Y Z a xy xz fx fy fz ax
  have lm := raq_medial w (read y p i Y ay bi fy) (read z q j Z aq bj fz) pq ij yz
  exact particle_trace_residual w two three ds twice fa uv tj da
    (ga x y z a p q l xy xz ax ay aq pq) (read x a b X₁ ax bx fx) lm

#print axioms particle_trace_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
