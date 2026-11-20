import HilbertPolya.CompactReturnSpectrum
import HilbertPolya.ShiftedNumberMatching

/-!
Transfer of return-generator trace balance to weighted traces on the SAME
ten-dimensional compact cubic section space. The section Hamiltonian and
its exact coefficient equivalence are the existing ones. Every weight
depending only on total degree preserves the opposite-generator-weight
cancellation. The trace without the generator insertion is calculated
separately on those same sections and with those same weights.

No spectral restriction or additional reproductive premise is introduced.
-/

noncomputable section
namespace HilbertPolya.GeneratorWeightedTrace

open Drk.FPL.CompactCubicSections
open HilbertPolya.CompactReturnSpectrum
open Matrix

def degree (j : Fin 10) : ℕ := firstDegree j + secondDegree j

def readoutMatrix (f : ℕ → ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal (fun j => f (degree j))

def coefficientReadout (f : ℕ → ℂ) : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun c j := f (degree j) * c j
  map_add' c d := by ext j; simp [mul_add]
  map_smul' a c := by ext j; simp [mul_left_comm]

/-- The weighted operator acts on actual compact kernel sections through the
same already-derived coefficient equivalence as the return Hamiltonian. -/
def sectionReadout (f : ℕ → ℂ) : sectionSpace →ₗ[ℂ] sectionSpace :=
  coordinateEquiv.conj (coefficientReadout f)

theorem readoutMatrix_action (f : ℕ → ℂ) (c : Fin 10 → ℂ) :
    (readoutMatrix f).mulVec c = coefficientReadout f c := by
  ext j
  simp [readoutMatrix, coefficientReadout, Matrix.mulVec, dotProduct,
    Matrix.diagonal, ite_mul]

theorem sectionReadout_on_coefficients (f : ℕ → ℂ) (c : Fin 10 → ℂ) :
    sectionReadout f (coordinateEquiv c) = coordinateEquiv (coefficientReadout f c) := by
  simp [sectionReadout, LinearEquiv.conj_apply]

/-- Both factors in the weighted trace are realized on the actual section
space, not on an independent matrix model. -/
theorem weightedHamiltonian_on_sections (f : ℕ → ℂ) (c : Fin 10 → ℂ) :
    sectionHamiltonian (sectionReadout f (coordinateEquiv c)) =
      coordinateEquiv ((hamiltonianMatrix * readoutMatrix f).mulVec c) := by
  rw [sectionReadout_on_coefficients, sectionHamiltonian_on_coefficients]
  rw [← Matrix.mulVec_mulVec, readoutMatrix_action, hamiltonianMatrix_action]

/-- The degree-dependent readout commutes with the same return Hamiltonian. -/
theorem readout_hamiltonian_commute (f : ℕ → ℂ) :
    hamiltonianMatrix * readoutMatrix f = readoutMatrix f * hamiltonianMatrix := by
  simp only [hamiltonianMatrix, readoutMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

/-- Opposite section-generator weights occur at the SAME total degree. Thus
the existing generator balance persists for every total-degree weight. -/
theorem weighted_hamiltonian_trace_zero (f : ℕ → ℂ) :
    (hamiltonianMatrix * readoutMatrix f).trace = 0 := by
  simp [hamiltonianMatrix, readoutMatrix, Matrix.diagonal_mul_diagonal,
    Matrix.trace, Fin.sum_univ_succ, degree, weight, firstDegree, secondDegree]
  ring

/-- With the existing exp(-itH) convention, the skew generator is -iH. -/
def sectionGeneratorMatrix : Matrix (Fin 10) (Fin 10) ℂ :=
  -Complex.I • hamiltonianMatrix

theorem weighted_generator_trace_zero (f : ℕ → ℂ) :
    (sectionGeneratorMatrix * readoutMatrix f).trace = 0 := by
  rw [sectionGeneratorMatrix, Matrix.smul_mul, Matrix.trace_smul,
    weighted_hamiltonian_trace_zero, smul_zero]

/-- The uninserted trace counts all retained sections with their actual
degree multiplicities 1,2,3,4. -/
theorem ordinary_trace (f : ℕ → ℂ) :
    (readoutMatrix f).trace = f 0 + 2 * f 1 + 3 * f 2 + 4 * f 3 := by
  simp [readoutMatrix, Matrix.trace, Fin.sum_univ_succ,
    degree, firstDegree, secondDegree]
  ring

def powerWeight (s : ℂ) (d : ℕ) : ℂ := (((d + 1 : ℕ) : ℂ) / 2) ^ (-s)

/-- These are exactly the native shifted-number complex-power weights on
the cubic monomials, not a newly chosen scalar evaluator. -/
theorem powerWeight_native (s : ℂ) (j : Fin 10) :
    powerWeight s (degree j) =
      (HilbertPolya.ShiftedNumberMatching.numberValue
        (firstDegree j, secondDegree j)) ^ (-s) := rfl

theorem native_generator_trace_zero (s : ℂ) :
    (sectionGeneratorMatrix * readoutMatrix (powerWeight s)).trace = 0 :=
  weighted_generator_trace_zero _

theorem native_ordinary_trace (s : ℂ) :
    (readoutMatrix (powerWeight s)).trace =
      (1/2 : ℂ)^(-s) + 2 * (1 : ℂ)^(-s) +
        3 * (3/2 : ℂ)^(-s) + 4 * (2 : ℂ)^(-s) := by
  rw [ordinary_trace]
  norm_num [powerWeight]

/-- Generator balance and a nonzero ordinary power trace hold together on
the same actual compact section realization, with exponent two. -/
theorem native_trace_at_two :
    (sectionGeneratorMatrix * readoutMatrix (powerWeight 2)).trace = 0 ∧
      (readoutMatrix (powerWeight 2)).trace = 25/3 ∧
      (readoutMatrix (powerWeight 2)).trace ≠ 0 := by
  have ht : (readoutMatrix (powerWeight 2)).trace = 25/3 := by
    rw [native_ordinary_trace]
    norm_num [Complex.cpow_neg, Complex.cpow_two]
  refine ⟨native_generator_trace_zero _, ht, ?_⟩
  rw [ht]
  norm_num

end HilbertPolya.GeneratorWeightedTrace
