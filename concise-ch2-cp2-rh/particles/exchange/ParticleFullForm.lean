import ParticlePairing
import ParticleFormSum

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

/-- The full pairing is Hermitian on applying the response. Its
    diagonal is a sum of three weighted norms. No cancellation can
    hide a nonconstant input. -/
theorem particle_full_form (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (first : ReportEdge Q e o e r U t U) (second : ReportEdge Q e o r t U k V)
    (last : ReportEdge Q e o t k k t V) :
    (∀ a b c d I J N W A E F G i j n m, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      Aligned Q e d → Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
      ExchangeAction Q e o U t U k k t I J N W A E F G →
      ExchangeAction Q e o U t U k k t a b c d i j n m →
      ∃ z s, am_star Q e o z s ∧
        (∀ v, ReportPairing Q e o r t k a b c d A E F G v ↔ SameRow Q v z) ∧
        ∀ v, ReportPairing Q e o r t k I J N W i j n m v ↔ SameRow Q v s) ∧
    ∀ I J N W A E F G, Aligned Q e I → Aligned Q e J → Aligned Q e N → Aligned Q e W →
      ExchangeAction Q e o U t U k k t I J N W A E F G →
      ∃ z, ro_real_square Q e o z ∧ (SameRow Q z o ↔ SameRow Q I J ∧ SameRow Q J N ∧ SameRow Q N W) ∧
        ∀ v, ReportPairing Q e o r t k I J N W A E F G v ↔ SameRow Q v z := by
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  have rk := an_sum_axis w rt am_unit four
  constructor
  · intro a b c d I J N W A E F G i j n m ra rb rc rd ri rj rn rw act alt
    obtain ⟨z,s,star,left,right⟩ := particle_form_sum w first second last ra rb rc rd ri rj rn rw
    exact ⟨z,s,star,
      fun v => (particle_pairing_edges w rr rt rk ra rb rc rd act).trans (left v),
      fun v => (particle_pairing_edges w rr rt rk ri rj rn rw alt).trans (right v)⟩
  intro I J N W A E F G ri rj rn rw act
  obtain ⟨z,nonneg,zero,all⟩ := particle_energy_sum w first second last ri rj rn rw
  exact ⟨z,nonneg,zero,fun v => (particle_pairing_edges w rr rt rk ri rj rn rw act).trans (all v)⟩

#print axioms particle_full_form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
