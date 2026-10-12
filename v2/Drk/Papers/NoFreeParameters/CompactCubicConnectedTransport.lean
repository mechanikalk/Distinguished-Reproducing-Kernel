import Drk.Papers.NoFreeParameters.ConnectedScalarTransport
import Drk.Papers.NoFreeParameters.RealEvaluationNormalizer
import Drk.Papers.NoFreeParameters.QuaternionicCircleContraction
import Drk.Papers.NoFreeParameters.CompactCubicWeightedQuarter
import Drk.Papers.NoFreeParameters.QuaternionicSemilinearObstruction

/-!
Connected transport of the SAME actual cubic evaluation family preserves
its scalar orientation. The local normalizer calculation first derives the
two possible scalar laws; continuity then selects the identity component.
No complex-linearity or invariant phase line is supplied as a hypothesis.

Continuity is stated on the ten actual coefficients. It is not inferred
from separately existing presentation limits. The quaternionic application
uses the previously calculated path from 1 to j in the actual unit group.
The carrier and its local energy family must still be identified with the
candidate's transported content before applying this result to selection.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicConnectedTransport

open CompactCubicSections CompactCubicEvaluationCommutant
open QuaternionicPhaseCharacter QuaternionicCircleContraction

private def coefficients (U : sectionSpace ≃ₗ[ℝ] sectionSpace) :
    (Fin 10 → ℂ) ≃ₗ[ℝ] (Fin 10 → ℂ) :=
  (coordinateEquiv.restrictScalars ℝ).trans
    (U.trans (coordinateEquiv.symm.restrictScalars ℝ))

private theorem coefficients_apply (U : sectionSpace ≃ₗ[ℝ] sectionSpace)
    (c : Fin 10 → ℂ) :
    coefficients U c = coordinateEquiv.symm (U (coordinateEquiv c)) := rfl

/-- Normalization of the calculated local family derives semilinearity;
connected continuity derives the positive scalar law on the entire carrier. -/
-- Review role: MAIN | CompactCubicConnectedTransport.linear_of_connected_energy
theorem linear_of_connected_energy {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (U : T → sectionSpace ≃ₗ[ℝ] sectionSpace)
    (hcontinuous : ∀ c : Fin 10 → ℂ,
      Continuous (fun t => coordinateEquiv.symm (U t (coordinateEquiv c))))
    (e : T → Vec → Vec) (he : ∀ t, Function.Surjective (e t))
    (a : T → Vec → ℝ) (ha : ∀ t z, a t z ≠ 0)
    (henergy : ∀ t z f, U t (energy z f) = a t z • energy (e t z) (U t f))
    (t₀ : T) (hidentity : U t₀ = LinearEquiv.refl ℝ sectionSpace) :
    ∀ t, ∀ b : ℂ, ∀ f, U t (b • f) = b • U t f := by
  have hscalar : ∀ t,
      (∀ b : ℂ, ∀ c, coefficients (U t) (b • c) = b • coefficients (U t) c) ∨
      (∀ b : ℂ, ∀ c, coefficients (U t) (b • c) = star b • coefficients (U t) c) := by
    intro t
    rcases RealEvaluationNormalizer.actual_complex_or_conjugate
        (U t) (e t) (he t) (a t) (ha t) (henergy t) with hp | hm
    · left
      intro b c
      simp only [coefficients_apply, map_smul, hp]
    · right
      intro b c
      simp only [coefficients_apply, map_smul, hm]
  have hlinear := ConnectedScalarTransport.linear_of_connected
    (fun t => coefficients (U t)) hcontinuous hscalar t₀ (by
      intro b c
      change coordinateEquiv.symm (U t₀ (coordinateEquiv (b • c))) =
        b • coordinateEquiv.symm (U t₀ (coordinateEquiv c))
      rw [hidentity]
      simp)
  intro t b f
  apply coordinateEquiv.symm.injective
  have h := hlinear t b (coordinateEquiv.symm f)
  change coordinateEquiv.symm (U t (coordinateEquiv (b • coordinateEquiv.symm f))) =
    b • coordinateEquiv.symm (U t (coordinateEquiv (coordinateEquiv.symm f))) at h
  simpa only [map_smul, LinearEquiv.apply_symm_apply] using h

/-- Quaternionic j lies in the identity component via the actual calculated
unit-quaternion path. Normalizing the full local energy family along that
path forces its scalar law to be complex-linear, not conjugate-linear. -/
-- Review role: MAIN | CompactCubicConnectedTransport.quaternionic_j_linear
theorem quaternionic_j_linear
    (ρ : PhaseGroup →* (sectionSpace ≃ₗ[ℝ] sectionSpace))
    (hcontinuous : ∀ c : Fin 10 → ℂ,
      Continuous (fun g => coordinateEquiv.symm (ρ g (coordinateEquiv c))))
    (e : PhaseGroup → Vec → Vec) (he : ∀ g, Function.Surjective (e g))
    (a : PhaseGroup → Vec → ℝ) (ha : ∀ g z, a g z ≠ 0)
    (henergy : ∀ g z f, ρ g (energy z f) = a g z • energy (e g z) (ρ g f)) :
    ∀ b : ℂ, ∀ f, ρ jPhase (b • f) = b • ρ jPhase f := by
  have hp : Continuous (fun t : ℝ => (t, (1 : unitary ℂ))) :=
    continuous_id.prodMk continuous_const
  have hpath : Continuous (fun t : ℝ => contraction t (1 : unitary ℂ)) := by
    convert contraction_continuous.comp hp using 1
  have h := linear_of_connected_energy
    (fun t : ℝ => ρ (contraction t 1))
    (fun c => (hcontinuous c).comp hpath)
    (fun t => e (contraction t 1)) (fun t => he (contraction t 1))
    (fun t => a (contraction t 1)) (fun t => ha (contraction t 1))
    (fun t => henergy (contraction t 1)) 0 (by
      change ρ (contraction 0 1) = LinearEquiv.refl ℝ sectionSpace
      rw [contraction_zero, map_one, map_one]
      rfl)
  simpa only [contraction_one] using h 1

/-- The full actual cubic input, with ANY nonzero constant scalar weight,
cannot extend to a continuous quaternionic action normalizing this same
evaluation family. No scalar law for j is assumed: it is derived above.
Identification with a candidate's carrier and input action remains explicit. -/
-- Review role: MAIN | CompactCubicConnectedTransport.no_quaternionic_constant_lift
theorem no_quaternionic_constant_lift
    (ρ : PhaseGroup →* (sectionSpace ≃ₗ[ℝ] sectionSpace))
    (hcontinuous : ∀ d : Fin 10 → ℂ,
      Continuous (fun g => coordinateEquiv.symm (ρ g (coordinateEquiv d))))
    (e : PhaseGroup → Vec → Vec) (he : ∀ g, Function.Surjective (e g))
    (a : PhaseGroup → Vec → ℝ) (ha : ∀ g z, a g z ≠ 0)
    (henergy : ∀ g z f, ρ g (energy z f) = a g z • energy (e g z) (ρ g f))
    (c : ℂ) (hc : c ≠ 0)
    (hi : ∀ f, ρ iPhase f = c • CompactCubicTransport.quarterInput f) : False := by
  let Q := CompactCubicTransport.quarterInput
  have hj := quaternionic_j_linear ρ hcontinuous e he a ha henergy
  let L : sectionSpace ≃ₗ[ℂ] sectionSpace := {
    toFun := ρ jPhase
    invFun := (ρ jPhase).symm
    left_inv := (ρ jPhase).left_inv
    right_inv := (ρ jPhase).right_inv
    map_add' := (ρ jPhase).map_add
    map_smul' := hj }
  have hiinv (f : sectionSpace) : ρ iPhase⁻¹ f = c⁻¹ • Q.symm f := by
    have h := congrArg (fun v : sectionSpace => c⁻¹ • Q.symm v)
      (hi ((ρ iPhase).symm f))
    change c⁻¹ • Q.symm (ρ iPhase ((ρ iPhase).symm f)) =
      c⁻¹ • Q.symm (c • Q ((ρ iPhase).symm f)) at h
    rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.symm_apply_apply,
      smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    simpa only [map_inv] using h.symm
  have hinvert (f : sectionSpace) : L (c • Q f) = c⁻¹ • Q.symm (L f) := by
    have h := congrArg ρ QuaternionicSemilinearObstruction.j_mul_i
    simp only [map_mul, map_inv] at h
    have hv := congrArg (fun A : sectionSpace ≃ₗ[ℝ] sectionSpace => A f) h
    change ρ jPhase (ρ iPhase f) = (ρ iPhase)⁻¹ (ρ jPhase f) at hv
    rw [hi] at hv
    rw [← map_inv, hiinv] at hv
    exact hv
  apply CompactCubicWeightedQuarter.no_constant_weight_inverter c hc L
  apply LinearMap.ext
  intro f
  have h := hinvert (L.symm f)
  simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.smul_apply, LinearEquiv.apply_symm_apply] using h

end Drk.FPL.CompactCubicConnectedTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
