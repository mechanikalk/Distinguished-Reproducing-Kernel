import Drk.Papers.NoFreeParameters.QuaternionicInvariantPlaneObstruction

set_option backward.isDefEq.respectTransparency false
open Drk.FPL QuaternionicInvariantPlaneObstruction QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding

example {G E : Type*} [Monoid G] [AddCommGroup E] [Module ℝ E]
    (ρ : G →* Module.End ℝ E) (L : Submodule ℝ E)
    (hpres : ∀ g x, x ∈ L → ρ g x ∈ L) (e : L ≃ₗ[ℝ] ℂ)
    (g : G) (v : L) :
    decodedRepresentation ρ L hpres e g (e v) =
      e ⟨ρ g v, hpres g v v.property⟩ :=
  decodedRepresentation_apply ρ L hpres e g v

example {G E : Type*} [Monoid G] [AddCommGroup E] [Module ℝ E]
    (ρ : G →* Module.End ℝ E) (L : Submodule ℝ E)
    (hpres : ∀ g x, x ∈ L → ρ g x ∈ L) (e : L ≃ₗ[ℝ] ℂ)
    (τ : G →* Module.End ℝ ℂ)
    (hτ : ∀ g (v : L), τ g (e v) = e ⟨ρ g v, hpres g v v.property⟩) :
    τ = decodedRepresentation ρ L hpres e :=
  decodedRepresentation_unique ρ L hpres e τ hτ

example {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ρ : PhaseGroup →* Module.End ℝ E) (L : Submodule ℝ E)
    (hpres : ∀ g x, x ∈ L → ρ g x ∈ L) (e : L ≃ₗ[ℝ] ℂ)
    (v : L) (hne : e v ≠ 0)
    (hcircle : ∀ ζ : unitary ℂ,
      e ⟨ρ (circleEmbedding ζ) v, hpres (circleEmbedding ζ) v v.property⟩ =
        (ζ : ℂ) * e v) : False :=
  no_invariant_plane_on_phase_orbit ρ L hpres e v hne hcircle

#print axioms decodedRepresentation_apply
#print axioms decodedRepresentation_unique
#print axioms no_invariant_plane_on_phase_orbit
