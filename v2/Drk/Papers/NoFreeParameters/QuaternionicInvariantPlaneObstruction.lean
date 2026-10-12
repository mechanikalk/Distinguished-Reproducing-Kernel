import Drk.Papers.NoFreeParameters.QuaternionicSemilinearObstruction

/-!
An ambient real-linear transport preserving a plane supplies its scalar
representation: restrict the ambient action and conjugate by the plane's
actual linear decoder. No scalar action is independently chosen.

Consequently, a plane carrying the same nonzero weight-one circle orbit
cannot remain invariant under the full unit-quaternion action. Plane
preservation, the decoder equivalence, and agreement with the same circle
orbit are explicit construction obligations. They are not derived here
from the abstract DRK interface, and no universal field exclusion is claimed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicInvariantPlaneObstruction

open QuaternionicPhaseCharacter QuaternionicPhaseEmbedding
open QuaternionicSemilinearObstruction

variable {G E : Type*} [Monoid G] [AddCommGroup E] [Module ℝ E]

/-- Restrict the supplied ambient action to a submodule it actually preserves. -/
-- Review role: SUPPORT | QuaternionicInvariantPlaneObstruction.restrictedRepresentation
def restrictedRepresentation (ρ : G →* Module.End ℝ E) (L : Submodule ℝ E)
    (hpres : ∀ g x, x ∈ L → ρ g x ∈ L) : G →* Module.End ℝ L where
  toFun g := (ρ g).restrict (hpres g)
  map_one' := by
    ext x
    change ρ 1 (x : E) = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g * h) (x : E) = ρ g (ρ h (x : E))
    rw [map_mul]
    rfl

/-- The scalar representation is forced by the actual decoder equivalence. -/
-- Review role: SUPPORT | QuaternionicInvariantPlaneObstruction.decodedRepresentation
def decodedRepresentation (ρ : G →* Module.End ℝ E) (L : Submodule ℝ E)
    (hpres : ∀ g x, x ∈ L → ρ g x ∈ L) (e : L ≃ₗ[ℝ] ℂ) :
    G →* Module.End ℝ ℂ :=
  e.conjRingEquiv.toMonoidHom.comp (restrictedRepresentation ρ L hpres)

/-- Evaluating the derived representation recovers the original ambient
transport through the decoder, on the same vector. -/
-- Review role: BRIDGE | QuaternionicInvariantPlaneObstruction.decodedRepresentation_apply
theorem decodedRepresentation_apply (ρ : G →* Module.End ℝ E)
    (L : Submodule ℝ E) (hpres : ∀ g x, x ∈ L → ρ g x ∈ L)
    (e : L ≃ₗ[ℝ] ℂ) (g : G) (v : L) :
    decodedRepresentation ρ L hpres e g (e v) =
      e ⟨ρ g v, hpres g v v.property⟩ := by
  change e (((ρ g).restrict (hpres g)) (e.symm (e v))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Decoder intertwining determines the scalar action uniquely; it cannot
be changed independently of the ambient transport. -/
-- Review role: MAIN | QuaternionicInvariantPlaneObstruction.decodedRepresentation_unique
theorem decodedRepresentation_unique (ρ : G →* Module.End ℝ E)
    (L : Submodule ℝ E) (hpres : ∀ g x, x ∈ L → ρ g x ∈ L)
    (e : L ≃ₗ[ℝ] ℂ) (τ : G →* Module.End ℝ ℂ)
    (hτ : ∀ g (v : L), τ g (e v) = e ⟨ρ g v, hpres g v v.property⟩) :
    τ = decodedRepresentation ρ L hpres e := by
  ext g z
  obtain ⟨v, rfl⟩ := e.surjective z
  rw [hτ, decodedRepresentation_apply]

/-- Full quaternionic transport cannot preserve a real phase plane whose
actual decoder carries the same nonzero circle weight. The forbidden scalar
representation is derived from the ambient one, rather than supplied. -/
-- Review role: MAIN | QuaternionicInvariantPlaneObstruction.no_invariant_plane_on_phase_orbit
theorem no_invariant_plane_on_phase_orbit
    (ρ : PhaseGroup →* Module.End ℝ E) (L : Submodule ℝ E)
    (hpres : ∀ g x, x ∈ L → ρ g x ∈ L) (e : L ≃ₗ[ℝ] ℂ)
    (v : L) (hne : e v ≠ 0)
    (hcircle : ∀ ζ : unitary ℂ,
      e ⟨ρ (circleEmbedding ζ) v, hpres (circleEmbedding ζ) v v.property⟩ =
        (ζ : ℂ) * e v) : False := by
  apply no_real_representation_on_phase_orbit (decodedRepresentation ρ L hpres e) hne
  intro ζ
  rw [decodedRepresentation_apply]
  exact hcircle ζ

end Drk.FPL.QuaternionicInvariantPlaneObstruction
