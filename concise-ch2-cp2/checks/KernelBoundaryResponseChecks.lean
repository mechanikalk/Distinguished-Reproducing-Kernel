import Drk.Papers.NoFreeParameters.KernelBoundaryResponse

/-! Check an actual kernel jet, independent real/phase response, explicit
return coefficients, and retained higher-dimensional response. These are
geometric component calculations, not full DRK realization tests. -/

noncomputable section
open Drk.FPL.KernelBoundaryResponse
open scoped InnerProductSpace

local instance (m : ℕ) : NormedSpace ℝ (Chart m) :=
  NormedSpace.restrictScalars ℝ ℂ (Chart m)

example : logResponse 2 (point 1) (point 1) = 1 := by
  norm_num [logResponse, point, EuclideanSpace.inner_single_left]

-- Nonzero phase is retained; horizontal membership does not set the entire
-- response's angular component to zero.
example : logResponse 2 (point 1) (Complex.I • point 1) = Complex.I := by
  norm_num [logResponse, point, EuclideanSpace.inner_single_left,
    inner_smul_right]
  ring

example : HasDerivAt
    (fun t : ℝ => kernel 2 (point 1 + t • seed 0) (point 1)) 0 0 := by
  have hd : HasDerivAt (fun t : ℝ => point 1 + t • seed 0) (seed 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (seed 0)).const_add (point 1)
  have h := kernel_hasDerivAt 2 (γ := fun t : ℝ => point 1 + t • seed 0)
    (z := point 1) (w := point 1)
    (by change point 1 + (0 : ℂ) • seed 0 = point 1; rw [zero_smul, add_zero]) hd
    (by rw [point_denominator]; norm_num)
  simpa [kernelJet, point, seed, EuclideanSpace.inner_single_left] using h

example (v : Chart 1)
    (hr : (logResponse 2 (point 1) v).re = 0)
    (hp : (logResponse 2 (point 1) v).im = 0) :
    ∃ α β : ℝ, Complex.I • v =
      α • seed 0 + β • geometricGenerator 1 (seed 0) := by
  apply two_return_exists_real_coefficients Complex.I 1 (by norm_num) v
  exact (horizontal_iff_responses_zero 2 (point 1) v
    (by rw [point_denominator]; norm_num)).mpr ⟨hr, hp⟩

example (v : Chart 0) (hv : v ∈ horizontal (point 0)) : v = 0 :=
  one_horizontal_zero v hv

example : twoResponse.C7 := two_response_c7

example {ρ : ℝ} (hρ : ρ ≠ 0) : (centeredTwoResponse ρ).C7 :=
  centered_two_response_c7 hρ

example {ρ : ℝ} (hρ : ρ ≠ 0) (v : Chart 1)
    (hv : v ∈ horizontal (center 1 ρ)) (κ : ℝ) (hκ : κ ≠ 0) (t : ℝ) :
    ∃ α β : ℝ, geometricFlow κ t v =
      α • seed 0 + β • geometricGenerator κ (seed 0) := by
  let c := Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I)
  exact ⟨(c * v 1).re, (c * v 1).im / κ,
    centered_two_return_real_factorization hρ v hv c κ hκ⟩

-- On the geometric C³ comparison, the entire raw kernel is preserved,
-- while the additional response is carried along. It is not a kernel defect.
example (κ t : ℝ) :
    (∀ z w : Chart 2,
      kernel 3 (geometricFlow κ t z) (geometricFlow κ t w) = kernel 3 z w) ∧
    third ∈ horizontal (point 2) ∧
    remainder (seed 1) (geometricFlow κ t third) ≠ 0 := by
  refine ⟨kernel_geometricFlow 3 κ t, third_horizontal, ?_⟩
  exact third_remainder_survives (Complex.exp_ne_zero _)

#print axioms kernel_hasDerivAt
#print axioms diagonal_jet_ratio
#print axioms horizontal_iff_responses_zero
#print axioms kernel_common_phase
#print axioms kernel_isometry
#print axioms horizontal_isometry
#print axioms geometricFlow_hasDerivAt_zero
#print axioms kernel_geometricFlow
#print axioms scalar_in_real_return_basis
#print axioms remainder_orthogonal
#print axioms remainder_eq_zero_iff
#print axioms phase_remainder_zero_iff
#print axioms phase_factorization_iff
#print axioms one_horizontal_zero
#print axioms two_horizontal_factorization
#print axioms two_return_real_factorization
#print axioms two_return_exists_real_coefficients
#print axioms two_return_containment
#print axioms two_response_c7
#print axioms center_horizontal_iff
#print axioms centered_two_factorization
#print axioms centered_two_return_real_factorization
#print axioms centered_two_return_containment
#print axioms centered_two_response_c7
#print axioms third_remainder
#print axioms third_remainder_survives
