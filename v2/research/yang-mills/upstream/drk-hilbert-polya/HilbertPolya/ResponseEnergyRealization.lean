import HilbertPolya.JointKernelCharacteristic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
Energy realization of the formal Casimir response band.

The response jet already carries D(F,G)=(G,(C+1)F/4).  On the real-frequency
band C=-1-4 tau^2, its Hamiltonian H=-iD is Hermitian for the energy metric
diag(tau^2,1).  A real coordinate scaling gives a Hermitian matrix in the
ordinary metric.  This is a finite-band realization, not a global Hilbert-space
domain or an identification of arithmetic frequencies. The variable `s` in
the final finite determinant identities is only the formal Casimir coordinate.
The zero-frequency energy metric is explicitly degenerate.
-/

noncomputable section
namespace HilbertPolya.ResponseEnergyRealization
open HilbertPolya.ResponseJet HilbertPolya.JointKernelCharacteristic

def bandGenerator (tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -(tau : ℂ)^2, 0]

def bandHamiltonian (tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • bandGenerator tau

def energyMetric (tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tau : ℂ)^2, 0; 0, 1]

def energy (tau : ℝ) (v : Fin 2 → ℂ) : ℝ :=
  tau^2 * Complex.normSq (v 0) + Complex.normSq (v 1)

def energyCoordinates (tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tau : ℂ), 0; 0, 1]

def normalizedHamiltonian (tau : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * tau; Complex.I * tau, 0]

theorem bandGenerator_eq_actual (tau : ℝ) :
    bandGenerator tau = responseBandMatrix (-1 - 4 * (tau : ℂ)^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bandGenerator, responseBandMatrix]
  ring

/-- The energy-band matrix acts on the existing formal response, rather than
on a newly postulated spectral basis. -/
theorem bandHamiltonian_on_actual_response (tau : ℝ) (f : PowerSeries ℂ)
    (hC : kernelResponseCasimir f = (-1 - 4 * (tau : ℂ)^2) • f)
    (v : Fin 2 → ℂ) :
    responseHamiltonian (v 0 • f, v 1 • f) =
      (((bandHamiltonian tau).mulVec v) 0 • f,
       ((bandHamiltonian tau).mulVec v) 1 • f) := by
  simp only [responseHamiltonian, LinearMap.smul_apply]
  rw [kernelScaleGenerator_on_band _ f hC]
  apply Prod.ext <;> ext n <;>
    simp [bandHamiltonian, bandGenerator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, smul_smul]
  ring

theorem energy_positive (tau : ℝ) (ht : tau ≠ 0) (v : Fin 2 → ℂ)
    (hv : v ≠ 0) : 0 < energy tau v := by
  have ht2 : 0 < tau^2 := sq_pos_of_ne_zero ht
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 1)
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h
      apply hv
      funext i
      fin_cases i <;> simp_all
    have h1p := Complex.normSq_pos.mpr hv1
    simp [energy, hv0, h1p]
  · have h0p := Complex.normSq_pos.mpr hv0
    dsimp [energy]
    exact add_pos_of_pos_of_nonneg (mul_pos ht2 h0p) h1

theorem energyMetric_hermitian (tau : ℝ) : (energyMetric tau).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energyMetric, Matrix.conjTranspose_apply]

theorem energyMetric_from_coordinates (tau : ℝ) :
    (energyCoordinates tau).conjTranspose * energyCoordinates tau = energyMetric tau := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energyCoordinates, energyMetric, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, pow_two]

theorem bandHamiltonian_energy_adjoint (tau : ℝ) :
    (bandHamiltonian tau).conjTranspose * energyMetric tau =
      energyMetric tau * bandHamiltonian tau := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bandHamiltonian, bandGenerator, energyMetric, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

/-- This intertwining uses multiplication only, and is valid even at threshold.
Its coordinate map is invertible precisely away from threshold. -/
theorem normalizedHamiltonian_intertwines (tau : ℝ) :
    energyCoordinates tau * bandHamiltonian tau =
      normalizedHamiltonian tau * energyCoordinates tau := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energyCoordinates, bandHamiltonian, bandGenerator, normalizedHamiltonian,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem energyCoordinates_det (tau : ℝ) :
    (energyCoordinates tau).det = (tau : ℂ) := by
  simp [energyCoordinates, Matrix.det_fin_two]

theorem energyCoordinates_det_ne_zero (tau : ℝ) (ht : tau ≠ 0) :
    (energyCoordinates tau).det ≠ 0 := by
  rw [energyCoordinates_det]
  exact_mod_cast ht

theorem normalizedHamiltonian_hermitian (tau : ℝ) :
    (normalizedHamiltonian tau).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHamiltonian, Matrix.conjTranspose_apply]

theorem normalizedHamiltonian_square (tau : ℝ) :
    normalizedHamiltonian tau * normalizedHamiltonian tau = (tau : ℂ)^2 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHamiltonian, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]

theorem positive_eigenvector (tau : ℝ) :
    (normalizedHamiltonian tau).mulVec ![1, Complex.I] =
      (tau : ℂ) • ![1, Complex.I] := by
  ext i
  fin_cases i <;>
    simp [normalizedHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ring_nf
    simp [Complex.I_sq]
  · ring

theorem negative_eigenvector (tau : ℝ) :
    (normalizedHamiltonian tau).mulVec ![1, -Complex.I] =
      -(tau : ℂ) • ![1, -Complex.I] := by
  ext i
  fin_cases i <;>
    simp [normalizedHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ring_nf
    simp [Complex.I_sq]
  · ring

/-- The eigenbasis is constant in the frequency. -/
def unitaryEigenbasis : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ) / 2) • !![1, 1; Complex.I, -Complex.I]

private theorem sqrt_two_squared : (Real.sqrt 2 : ℂ)^2 = 2 := by
  norm_cast
  norm_num

theorem unitaryEigenbasis_adjoint_mul :
    unitaryEigenbasis.conjTranspose * unitaryEigenbasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryEigenbasis, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;>
    ring_nf <;> simp [Complex.I_sq, sqrt_two_squared] <;> norm_num [map_ofNat]

theorem unitaryEigenbasis_mul_adjoint :
    unitaryEigenbasis * unitaryEigenbasis.conjTranspose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryEigenbasis, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;>
    ring_nf <;> simp [Complex.I_sq, sqrt_two_squared] <;> norm_num [map_ofNat]

theorem unitaryEigenbasis_intertwines (tau : ℝ) :
    normalizedHamiltonian tau * unitaryEigenbasis =
      unitaryEigenbasis * !![(tau : ℂ), 0; 0, -(tau : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryEigenbasis, normalizedHamiltonian, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem normalizedHamiltonian_unitary_diagonalization (tau : ℝ) :
    unitaryEigenbasis.conjTranspose * normalizedHamiltonian tau * unitaryEigenbasis =
      !![(tau : ℂ), 0; 0, -(tau : ℂ)] := by
  rw [Matrix.mul_assoc, unitaryEigenbasis_intertwines, ← Matrix.mul_assoc,
    unitaryEigenbasis_adjoint_mul, Matrix.one_mul]

theorem threshold_energy_degenerate :
    (![1, 0] : Fin 2 → ℂ) ≠ 0 ∧ energy 0 ![1, 0] = 0 := by
  constructor
  · intro h
    have := congrFun h 0
    norm_num at this
  · simp [energy]

theorem threshold_metric_det_zero : (energyMetric 0).det = 0 := by
  simp [energyMetric, Matrix.det_fin_two]

def relativeBandDeterminant (tau : ℝ) (s : ℂ) : ℂ :=
  responseBandCharacteristic (-1 - 4 * (tau : ℂ)^2) s /
    responseBandCharacteristic (-1 - 4 * (tau : ℂ)^2) (3 / 2)

theorem squared_frequency_add_one_ne_zero (tau : ℝ) : (tau : ℂ)^2 + 1 ≠ 0 := by
  have h : tau^2 + 1 ≠ 0 := by positivity
  exact_mod_cast h

/-- The normalized determinant of one formal response band. -/
theorem relativeBandDeterminant_resolvent_factor (tau : ℝ) (s : ℂ) :
    relativeBandDeterminant tau s =
      1 + ((s - 1 / 2)^2 - 1) / ((tau : ℂ)^2 + 1) := by
  simp only [relativeBandDeterminant, responseBandCharacteristic_real_axis]
  have h := squared_frequency_add_one_ne_zero tau
  have h' : 1 + (tau : ℂ)^2 ≠ 0 := by simpa [add_comm] using h
  norm_num
  field_simp [h, h']
  ring

theorem relativeBandDeterminant_reference (tau : ℝ) :
    relativeBandDeterminant tau (3 / 2) = 1 := by
  rw [relativeBandDeterminant_resolvent_factor]
  norm_num

theorem relativeBandDeterminant_reflection (tau : ℝ) (s : ℂ) :
    relativeBandDeterminant tau (1 - s) = relativeBandDeterminant tau s := by
  simp only [relativeBandDeterminant_resolvent_factor]
  congr 2
  ring

end HilbertPolya.ResponseEnergyRealization
