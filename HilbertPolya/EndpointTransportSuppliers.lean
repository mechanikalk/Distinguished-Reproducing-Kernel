import HilbertPolya.PositiveStiffnessEnergy
import HilbertPolya.CasimirChannelMetric
import HilbertPolya.SkewScaleQuadratic

/-!
Explicit metric and transport suppliers on the existing response band.
A native finite endpoint zero supplies the positive weight, Hamiltonian
adjointness, scale skew-adjointness, nonstationarity, weak matching, and
four-channel standard-metric preservation for the same Casimir parameter.
The coefficient vector below embeds faithfully into the existing formal
radial response; no unrelated matrices or auxiliary matching hypotheses enter
the endpoint package. A positive-stiffness nonreal endpoint has the same
suppliers. These are finite-band statements, not an infinite operator-domain
construction or an arithmetic-zero admission theorem.
-/

noncomputable section
namespace HilbertPolya.EndpointTransportSuppliers

open Matrix
open scoped ComplexOrder
open HilbertPolya.ResponseJet
open HilbertPolya.JointKernelCharacteristic
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirChannelMetric
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.PositiveStiffnessEnergy
open HilbertPolya.SkewScaleQuadratic

/-- The normalized coefficient vector of the already defined first-order jet. -/
def responseBandVector (z : ℂ) : Fin 2 → ℂ := ![1, z - 1 / 2]

theorem responseBandVector_ne_zero (z : ℂ) : responseBandVector z ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [responseBandVector] at h0

/-- The new notation names exactly the coefficients of `kernelScaleJet`. -/
theorem responseBandVector_embedding (z : ℂ) :
    ((responseBandVector z) 0 • radialResponse z,
      (responseBandVector z) 1 • radialResponse z) = kernelScaleJet z := by
  simp [responseBandVector, kernelScaleJet]

/-- The same actual scale matrix acts with the first-order rate of the jet. -/
theorem responseBandVector_scale_eigen (z : ℂ) :
    (responseBandMatrix (casimir z)).mulVec (responseBandVector z) =
      (z - 1 / 2) • responseBandVector z := by
  ext i
  fin_cases i <;>
    simp [responseBandMatrix, responseBandVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, casimir]
  ring

/-- The full two-component band's Casimir is the scalar used in its response. -/
theorem responseBandMatrix_scaleCasimir (μ : ℂ) :
    scaleCasimir (responseBandMatrix μ) = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleCasimir, responseBandMatrix] <;> ring

/-- Weak matching for this band is an evaluated identity, independent of positivity. -/
theorem responseBandVector_weak_match (z : ℂ) :
    skewWeakResidual (diagonalEnergy (z.im ^ 2)) (responseBandMatrix (casimir z))
      (casimir z) (responseBandVector z) = 0 := by
  apply weak_match_of_eigenvector
  rw [responseBandMatrix_scaleCasimir]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The finite matrix Hamiltonian is the action on the same normalized formal band. -/
theorem responseBandVector_actual_hamiltonian (z : ℂ) :
    responseHamiltonian (kernelScaleJet z) =
      (((generalHamiltonian (casimir z)).mulVec (responseBandVector z)) 0 • radialResponse z,
        ((generalHamiltonian (casimir z)).mulVec (responseBandVector z)) 1 • radialResponse z) := by
  rw [← responseBandVector_embedding]
  exact radialResponse_hamiltonian_action z (responseBandVector z)

private theorem canonical_energy_of_positive_energy (z : ℂ)
    (hpos : AdmitsPositiveEnergy (casimir z)) :
    0 < z.im ^ 2 ∧ EnergyAdjoint (casimir z) (z.im ^ 2) := by
  obtain ⟨w, hw, ha⟩ := hpos
  have he := energy_weight_unique z w hw ha
  rw [he] at hw ha
  exact ⟨hw, ha⟩

private theorem canonical_scale_skew (z : ℂ)
    (hadj : EnergyAdjoint (casimir z) (z.im ^ 2)) :
    (responseBandMatrix (casimir z)).conjTranspose * diagonalEnergy (z.im ^ 2) =
      -(diagonalEnergy (z.im ^ 2) * responseBandMatrix (casimir z)) := by
  have hcoef := (energyAdjoint_iff (casimir z) (z.im ^ 2)).mp hadj
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [responseBandMatrix, diagonalEnergy, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, hcoef]

private theorem responseBandVector_nonstationary (z : ℂ) (hi : z.im ≠ 0) :
    (responseBandMatrix (casimir z)).mulVec (responseBandVector z) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [responseBandMatrix, responseBandVector, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h0
  have him := congrArg Complex.im h0
  simp at him
  exact hi him

private theorem four_channel_from_line (z : ℂ) (hr : z.re = 1 / 2) :
    casimirCycleMatrix z ^ 4 = 1 ∧
      (casimirCycleMatrix z).conjTranspose * casimirCycleMatrix z = 1 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hr
    norm_num at hr
  exact ⟨casimirCycleMatrix_fourth_eq_one z hz0 hz1,
    (casimirCycleMatrix_unitary_iff_critical_line z hz0 hz1).mpr hr⟩

/-- The native endpoint supplies positive energy; there is no `hpos` input. -/
theorem positive_energy_of_native_endpoint (N : ℕ) (z : ℂ)
    (hz : projectorResponse (casimir z) (N + 1) = 0) :
    AdmitsPositiveEnergy (casimir z) :=
  (positive_energy_iff_casimir_region (casimir z)).mpr
    (negative_region_of_projectorResponse_zero N (casimir z) hz)

/-- The positive metric is explicitly `diag(z.im², 1)` on the actual response band. -/
theorem canonical_energy_of_native_endpoint (N : ℕ) (z : ℂ)
    (hz : projectorResponse (casimir z) (N + 1) = 0) :
    0 < z.im ^ 2 ∧ (diagonalEnergy (z.im ^ 2)).PosDef ∧
      (generalHamiltonian (casimir z)).conjTranspose * diagonalEnergy (z.im ^ 2) =
        diagonalEnergy (z.im ^ 2) * generalHamiltonian (casimir z) := by
  obtain ⟨hw, ha⟩ := canonical_energy_of_positive_energy z
    (positive_energy_of_native_endpoint N z hz)
  exact ⟨hw, (diagonalEnergy_posDef_iff _).mpr hw, ha⟩

theorem scale_skew_of_native_endpoint (N : ℕ) (z : ℂ)
    (hz : projectorResponse (casimir z) (N + 1) = 0) :
    (responseBandMatrix (casimir z)).conjTranspose * diagonalEnergy (z.im ^ 2) =
      -(diagonalEnergy (z.im ^ 2) * responseBandMatrix (casimir z)) :=
  canonical_scale_skew z (canonical_energy_of_native_endpoint N z hz).2.2

theorem nonstationary_of_native_endpoint (N : ℕ) (z : ℂ)
    (hz : projectorResponse (casimir z) (N + 1) = 0) :
    responseBandVector z ≠ 0 ∧
      (responseBandMatrix (casimir z)).mulVec (responseBandVector z) ≠ 0 := by
  have hi := ((positive_energy_iff_critical_line z).mp
    (positive_energy_of_native_endpoint N z hz)).2
  exact ⟨responseBandVector_ne_zero z, responseBandVector_nonstationary z hi⟩

/-- The weak match uses the same metric, scale generator, vector, and Casimir. -/
theorem skew_match_suppliers_of_native_endpoint (N : ℕ) (z : ℂ)
    (hz : projectorResponse (casimir z) (N + 1) = 0) :
    (diagonalEnergy (z.im ^ 2)).PosDef ∧
      (responseBandMatrix (casimir z)).conjTranspose * diagonalEnergy (z.im ^ 2) =
        -(diagonalEnergy (z.im ^ 2) * responseBandMatrix (casimir z)) ∧
      (responseBandMatrix (casimir z)).mulVec (responseBandVector z) ≠ 0 ∧
      skewWeakResidual (diagonalEnergy (z.im ^ 2)) (responseBandMatrix (casimir z))
        (casimir z) (responseBandVector z) = 0 :=
  ⟨(canonical_energy_of_native_endpoint N z hz).2.1,
    scale_skew_of_native_endpoint N z hz,
    (nonstationary_of_native_endpoint N z hz).2,
    responseBandVector_weak_match z⟩

theorem four_channel_of_native_endpoint (N : ℕ) (z : ℂ)
    (hz : projectorResponse (casimir z) (N + 1) = 0) :
    casimirCycleMatrix z ^ 4 = 1 ∧
      (casimirCycleMatrix z).conjTranspose * casimirCycleMatrix z = 1 :=
  four_channel_from_line z ((positive_energy_iff_critical_line z).mp
    (positive_energy_of_native_endpoint N z hz)).1

/-- Positivity and nonrealness for a deformed endpoint supply the identical
finite response-band metric and matching data. -/
theorem transport_suppliers_of_nonreal_deformed_endpoint
    (s : ℕ → ℝ) (hs : ∀ d, 0 < s d) (N : ℕ) (z : ℂ) (hi : z.im ≠ 0)
    (hz : deformedResponse s (casimir z) (N + 1) = 0) :
    0 < z.im ^ 2 ∧ (diagonalEnergy (z.im ^ 2)).PosDef ∧
      EnergyAdjoint (casimir z) (z.im ^ 2) ∧
      (responseBandMatrix (casimir z)).conjTranspose * diagonalEnergy (z.im ^ 2) =
        -(diagonalEnergy (z.im ^ 2) * responseBandMatrix (casimir z)) ∧
      responseBandVector z ≠ 0 ∧
      (responseBandMatrix (casimir z)).mulVec (responseBandVector z) ≠ 0 ∧
      skewWeakResidual (diagonalEnergy (z.im ^ 2)) (responseBandMatrix (casimir z))
        (casimir z) (responseBandVector z) = 0 ∧
      casimirCycleMatrix z ^ 4 = 1 ∧
      (casimirCycleMatrix z).conjTranspose * casimirCycleMatrix z = 1 := by
  obtain ⟨hr, hp, _⟩ := critical_line_of_nonreal_deformedResponse_zero false s hs N z hi hz
  obtain ⟨hw, ha⟩ := canonical_energy_of_positive_energy z hp
  obtain ⟨hfour, hmetric⟩ := four_channel_from_line z hr
  exact ⟨hw, (diagonalEnergy_posDef_iff _).mpr hw, ha, canonical_scale_skew z ha,
    responseBandVector_ne_zero z, responseBandVector_nonstationary z hi,
    responseBandVector_weak_match z, hfour, hmetric⟩

end HilbertPolya.EndpointTransportSuppliers
