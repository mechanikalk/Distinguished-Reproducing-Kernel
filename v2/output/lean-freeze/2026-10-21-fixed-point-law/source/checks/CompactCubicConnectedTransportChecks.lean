import Drk.Papers.NoFreeParameters.CompactCubicConnectedTransport
import Drk.Papers.NoFreeParameters.CompactCubicSemilinearTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.CompactCubicConnectedTransport Drk.FPL.CompactCubicSections
open Drk.FPL.CompactCubicEvaluationCommutant
open Drk.FPL.QuaternionicPhaseCharacter
open Drk.FPL.CompactCubicSemilinearTransport

private def complexMap (U : sectionSpace ≃ₗ[ℝ] sectionSpace)
    (h : ∀ a : ℂ, ∀ f, U (a • f) = a • U f) : sectionSpace →ₗ[ℂ] sectionSpace where
  toFun := U
  map_add' := U.map_add
  map_smul' := h

-- The actual constant identity family meets the complete energy-family
-- hypotheses without any additional scalar-category assumption.
example : ∀ _t : ℝ, ∀ a : ℂ, ∀ f : sectionSpace,
    (LinearEquiv.refl ℝ sectionSpace) (a • f) =
      a • (LinearEquiv.refl ℝ sectionSpace) f := by
  exact linear_of_connected_energy (fun _ : ℝ => LinearEquiv.refl ℝ sectionSpace)
    (fun c => by simpa using (continuous_const (y := c)))
    (fun _ => id) (fun _ => Function.surjective_id) (fun _ _ => 1)
    (fun _ _ => one_ne_zero) (by intro t z f; simp) 0 rfl

-- The real conjugation map exists on all ten coefficients, but it cannot
-- be the endpoint of a connected identity-based family normalizing all
-- actual affine evaluation energies under the stated coverage hypotheses.
example (U : ℝ → sectionSpace ≃ₗ[ℝ] sectionSpace)
    (hc : ∀ c : Fin 10 → ℂ,
      Continuous (fun t => coordinateEquiv.symm (U t (coordinateEquiv c))))
    (e : ℝ → Vec → Vec) (he : ∀ t, Function.Surjective (e t))
    (a : ℝ → Vec → ℝ) (ha : ∀ t z, a t z ≠ 0)
    (henergy : ∀ t z f, U t (energy z f) = a t z • energy (e t z) (U t f))
    (h0 : U 0 = LinearEquiv.refl ℝ sectionSpace)
    (h1 : U 1 = conjugation) : False := by
  have hlin := linear_of_connected_energy U hc e he a ha henergy 0 h0 1
  apply conjugation_not_complex_linear
  exact ⟨complexMap (U 1) hlin, fun f => congrArg (fun T => T f) h1⟩

-- The quaternionic endpoint uses the calculated path from 1 to j. It does
-- not presume that the hypothetical representation was complex-linear.
example (ρ : PhaseGroup →* (sectionSpace ≃ₗ[ℝ] sectionSpace))
    (hc : ∀ c : Fin 10 → ℂ,
      Continuous (fun g => coordinateEquiv.symm (ρ g (coordinateEquiv c))))
    (e : PhaseGroup → Vec → Vec) (he : ∀ g, Function.Surjective (e g))
    (a : PhaseGroup → Vec → ℝ) (ha : ∀ g z, a g z ≠ 0)
    (henergy : ∀ g z f, ρ g (energy z f) = a g z • energy (e g z) (ρ g f))
    (hj : ρ jPhase = conjugation) : False := by
  have hlin := quaternionic_j_linear ρ hc e he a ha henergy
  apply conjugation_not_complex_linear
  exact ⟨complexMap (ρ jPhase) hlin, fun f => congrArg (fun T => T f) hj⟩

-- The calculated determinant-normalized projective quarter has the weight i.
-- That normalization is included in the obstruction; it is not discarded.
example (ρ : PhaseGroup →* (sectionSpace ≃ₗ[ℝ] sectionSpace))
    (hc : ∀ d : Fin 10 → ℂ,
      Continuous (fun g => coordinateEquiv.symm (ρ g (coordinateEquiv d))))
    (e : PhaseGroup → Vec → Vec) (he : ∀ g, Function.Surjective (e g))
    (a : PhaseGroup → Vec → ℝ) (ha : ∀ g z, a g z ≠ 0)
    (henergy : ∀ g z f, ρ g (energy z f) = a g z • energy (e g z) (ρ g f))
    (hi : ∀ f, ρ iPhase f = Drk.FPL.CompactCubicWeightedQuarter.weightedInput f) :
    False := by
  apply no_quaternionic_constant_lift ρ hc e he a ha henergy
    Complex.I Complex.I_ne_zero
  intro f
  rw [hi, Drk.FPL.CompactCubicWeightedQuarter.weightedInput_eq_smul]

#print axioms linear_of_connected_energy
#print axioms quaternionic_j_linear
#print axioms no_quaternionic_constant_lift
