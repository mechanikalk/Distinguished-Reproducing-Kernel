import ParticleTraceParts
import ParticleTraceExact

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

/-- The decomposition works for every pair of compact motions whose
    images add to the input. It requires no choice of product. -/
theorem particle_trace_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o) :
    ∀ R' S', TableAction K R' → TableAction K S' →
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
      (∀ x y, R' x y ↔ S' y x) ∧
      (∀ F' p, TraceGain Q e o R' S' F' p ↔ TraceGain Q e o S' R' F' p) ∧
      ∀ F', SectionSpan Q e o (fun _ => True) K F' →
        (∀ p, TraceGain Q e o R' S' F' p → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
        ∃ A' B' C' D', TraceParts Q e o r g h K R' S' F' A' B' C' D' ∧
          ∀ U' V' W' Z', TraceParts Q e o r g h K R' S' F' U' V' W' Z' →
            Equivalent A' U' ∧ Equivalent B' V' ∧ Equivalent C' W' ∧ Equivalent D' Z' := by
  intro R' S' ck dk back
  have inv := particle_factor_inverse w kc lp ck dk back
  refine ⟨inv,fun _ _ => particle_trace_reverse w,?_⟩
  intro F' sf
  obtain ⟨A',B',C',D',parts⟩ := particle_trace_parts w kc two three neg opp ck dk back inv sf
  refine ⟨?_,A',B',C',D',parts,?_⟩
  · rintro p gain ⟨x,z,fx,live⟩
    exact particle_trace_only w kc lp two three neg opp ck dk back inv sf gain fx live
  intro U' V' W' Z' other
  exact particle_trace_parts_unique w kc lp two three neg opp ck dk back inv sf parts other

#print axioms particle_trace_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
