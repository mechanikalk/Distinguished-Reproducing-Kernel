import ParticlePairOrder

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

/-- At any attained order every change of reversal changes a partner
    by a single multiplier. Hence the initial two-line cover reduces
    to a single partner line. -/
theorem particle_pair_global (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K j H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    OnePartnerLine Q e o K L H' := by
  obtain ⟨Z',base,units⟩ := particle_reverse_exists w kc lp
  obtain ⟨A',sa,ha⟩ := particle_partner_span w kc lp base ph.1
  have order : SectionOrder Q e o K j := ⟨H',ph.1,live,ph.2⟩
  refine ⟨A',sa,?_⟩
  intro R' rev cells
  obtain ⟨S',ss,hs⟩ := particle_partner_span w kc lp rev ph.1
  obtain ⟨_,_,_,_,all⟩ := particle_partner_global w kc lp two three rev cells base units
  obtain ⟨a,_,_,move⟩ := all j order
  exact ⟨S',ss,hs,a,(move H' S' A' ph ss sa hs ha).1⟩

theorem particle_pair_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    (TwoPartnerLines Q e o K L H' ↔ OnePartnerLine Q e o K L H') ∧
      (OnePartnerLine Q e o K L H' ↔ ∃ j, PowerSpace Q e o K j H') := by
  have order := particle_pair_order w kc lp two three four sh live
  have all : TwoPartnerLines Q e o K L H' → ∃ j, PowerSpace Q e o K j H' := by
    intro cover
    obtain ⟨j,_,ph,_⟩ := order cover
    exact ⟨j,ph⟩
  have one : (∃ j, PowerSpace Q e o K j H') → OnePartnerLine Q e o K L H' := by
    rintro ⟨_,ph⟩
    exact particle_pair_global w kc lp two three ph live
  exact ⟨⟨fun cover => one (all cover),particle_pair_cover⟩,
    ⟨fun unique => all (particle_pair_cover unique),one⟩⟩

#print axioms particle_pair_global
#print axioms particle_pair_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
