import HilbertPolya.ResponseJet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Characteristic factors of the existing formal response-jet generator.

The band matrix is derived by restricting kernelScaleGenerator to a normalized
Casimir eigenresponse. Its characteristic factors are not defined from zeta zeros.
The finite products below take their frequencies as explicit inputs. The
variable `s` is the formal Casimir coordinate from ResponseJet; none of the
shifted-coordinate identities identifies an arithmetic argument or an
arithmetic zero with a response band.
-/

noncomputable section
namespace HilbertPolya.JointKernelCharacteristic
open HilbertPolya.ResponseJet

/-- Restrict the already defined response generator to a Casimir eigenmode. -/
theorem kernelScaleGenerator_on_band (mu : ℂ) (f : PowerSeries ℂ)
    (hC : kernelResponseCasimir f = mu • f) (a b : ℂ) :
    kernelScaleGenerator (a • f, b • f) =
      (b • f, (((mu + 1) / 4) * a) • f) := by
  rw [kernelScaleGenerator_apply]
  apply Prod.ext
  · rfl
  · simp only [map_smul, hC]
    ext n
    simp only [map_smul, map_add, smul_eq_mul]
    ring

noncomputable def responseBandMatrix (mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; (mu + 1) / 4, 0]

/-- The matrix coefficients are those of the actual restricted generator. -/
theorem responseBandMatrix_action (mu : ℂ) (f : PowerSeries ℂ)
    (hC : kernelResponseCasimir f = mu • f) (v : Fin 2 → ℂ) :
    kernelScaleGenerator (v 0 • f, v 1 • f) =
      (((responseBandMatrix mu).mulVec v) 0 • f,
        ((responseBandMatrix mu).mulVec v) 1 • f) := by
  rw [kernelScaleGenerator_on_band mu f hC]
  simp [responseBandMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The canonical constant coefficient makes the two-component realization
faithful, so its determinant is not a matrix assigned to a zero response. -/
theorem responseBand_embedding_injective (f : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 f = 1) :
    Function.Injective (fun v : Fin 2 → ℂ => (v 0 • f, v 1 • f)) := by
  intro v w h
  have hfirst := congrArg (fun p : KernelScaleJet => PowerSeries.coeff 0 p.1) h
  have hsecond := congrArg (fun p : KernelScaleJet => PowerSeries.coeff 0 p.2) h
  funext i
  fin_cases i
  · simpa [h0] using hfirst
  · simpa [h0] using hsecond

noncomputable def responseBandCharacteristic (mu s : ℂ) : ℂ :=
  (Matrix.diagonal (fun _ : Fin 2 => s - 1 / 2) - responseBandMatrix mu).det

theorem responseBandCharacteristic_formula (mu s : ℂ) :
    responseBandCharacteristic mu s = (s - 1 / 2) ^ 2 - (mu + 1) / 4 := by
  simp [responseBandCharacteristic, responseBandMatrix, Matrix.det_fin_two]
  ring

theorem responseBandCharacteristic_casimir (mu s : ℂ) :
    responseBandCharacteristic mu s = (casimir s - mu) / 4 := by
  rw [responseBandCharacteristic_formula]
  dsimp [casimir]
  ring

theorem responseBandCharacteristic_zero_iff (mu s : ℂ) :
    responseBandCharacteristic mu s = 0 ↔ casimir s = mu := by
  rw [responseBandCharacteristic_casimir, div_eq_zero_iff]
  norm_num [sub_eq_zero]

/-- Use a real coordinate on the already established Casimir axis. -/
theorem responseBandCharacteristic_real_axis (tau : ℝ) (s : ℂ) :
    responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2) s =
      (s - 1 / 2) ^ 2 + (tau : ℂ) ^ 2 := by
  rw [responseBandCharacteristic_formula]
  ring

theorem responseBandCharacteristic_factorization (tau : ℝ) (s : ℂ) :
    responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2) s =
      (s - ((1 / 2 : ℂ) + (tau : ℂ) * Complex.I)) *
      (s - ((1 / 2 : ℂ) - (tau : ℂ) * Complex.I)) := by
  rw [responseBandCharacteristic_real_axis]
  ring_nf
  simp [Complex.I_sq]

theorem responseBandCharacteristic_roots (tau : ℝ) (s : ℂ) :
    responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2) s = 0 ↔
      s = (1 / 2 : ℂ) + (tau : ℂ) * Complex.I ∨
      s = (1 / 2 : ℂ) - (tau : ℂ) * Complex.I := by
  rw [responseBandCharacteristic_factorization, mul_eq_zero]
  simp only [sub_eq_zero]

/-- A finite collection of genuine band factors has only their band roots.
The list of frequencies is explicit input, not a recovered arithmetic spectrum. -/
theorem responseBandCharacteristic_finite_roots (n : ℕ) (tau : Fin n → ℝ) (s : ℂ) :
    (∏ j, responseBandCharacteristic (-1 - 4 * (tau j : ℂ) ^ 2) s) = 0 ↔
      ∃ j, s = (1 / 2 : ℂ) + (tau j : ℂ) * Complex.I ∨
        s = (1 / 2 : ℂ) - (tau j : ℂ) * Complex.I := by
  simp [Finset.prod_eq_zero_iff, responseBandCharacteristic_roots]


/-- Every real frequency is permitted by the local characteristic relation. -/
theorem responseBandCharacteristic_every_real_frequency (tau : ℝ) :
    responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2)
      (1 / 2 + (tau : ℂ) * Complex.I) = 0 :=
  (responseBandCharacteristic_roots tau _).mpr (Or.inl rfl)

/-- The existing formal Hamiltonian convention U(t)=exp(i t H), hence H=-iD. -/
def responseHamiltonian : KernelScaleJet →ₗ[ℂ] KernelScaleJet :=
  (-Complex.I) • kernelScaleGenerator

theorem responseHamiltonian_eigen (s : ℂ) :
    responseHamiltonian (kernelScaleJet s) =
      (-Complex.I * (s - 1 / 2)) • kernelScaleJet s := by
  simp only [responseHamiltonian, LinearMap.smul_apply, kernelScaleJet_eigen, smul_smul]

/-- The spectral square already present in the response construction. -/
theorem responseHamiltonian_square (v : KernelScaleJet) :
    (4 : ℂ) • responseHamiltonian (responseHamiltonian v) =
      -(kernelResponseCasimir v.1 + v.1, kernelResponseCasimir v.2 + v.2) := by
  simp only [responseHamiltonian, LinearMap.smul_apply, map_smul, smul_smul,
    kernelScaleGenerator_apply, Prod.smul_mk, Prod.neg_mk]
  apply Prod.ext <;> ext n <;>
    simp only [map_smul, map_add, map_neg, smul_eq_mul] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- The corresponding squared frequency is -(s-1/2)^2. -/
theorem squared_frequency_casimir (s : ℂ) :
    -(casimir s + 1) / 4 = -(s - 1 / 2) ^ 2 := by
  unfold casimir
  ring

theorem squared_frequency_on_line (tau : ℝ) :
    -(casimir (1 / 2 + (tau : ℂ) * Complex.I) + 1) / 4 = (tau : ℂ) ^ 2 := by
  rw [squared_frequency_casimir]
  ring_nf
  simp [Complex.I_sq]

end HilbertPolya.JointKernelCharacteristic
