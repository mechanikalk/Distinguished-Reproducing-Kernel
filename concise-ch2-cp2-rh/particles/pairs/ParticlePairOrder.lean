import ParticlePairThree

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

/-- A two-line cover determines one homogeneous order for the input. -/
theorem particle_pair_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (cover : TwoPartnerLines Q e o K L H') :
    ∃ j, SectionOrder Q e o K j ∧ PowerSpace Q e o K j H' ∧
      ∀ n, PowerSpace Q e o K n H' → SameRow Q n j := by
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨h,gain⟩ := particle_pair_three w kc lp two three sh live cover turn
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨j,order,pow⟩ := (particle_phase_live w kc lp two three i h turn).mp
    ⟨H',x,z,⟨sh,gain⟩,hx,nz⟩
  have ph : PowerSpace Q e o K j H' :=
    ⟨sh,(particle_phase_grade w kc lp two three four turn order sh).mpr ⟨h,pow,gain⟩⟩
  exact ⟨j,order,ph,fun _ other => particle_order_separate w kc two three other ph hx nz⟩

#print axioms particle_pair_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
