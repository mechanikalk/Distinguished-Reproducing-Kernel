import YangMills.NativeRadialGap

/-!
The half-unit route uses compactRate from the upstream development unchanged.
Its existing eigenvalues are 1/2,1,3/2,2 and 4 A^2-I=C. We prove its sharp
quadratic-form floor and the sharp half-unit gap of A-(1/2)I above the constant
radial mode, in the SAME projection-rank metric. Identifying this native rate
with a physical time-translation generator is a separate open obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace YangMills.NativeRateGap

open Matrix HilbertPolya.NativeRadialSymbol HilbertPolya.NativeCasimirQuadratic
open YangMills.NativeRadialGap

/-- Quadratic form of the existing rate in its existing rank metric. -/
def rateQuadratic (v : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, star (v i) * (rankGram.mulVec (compactRate.mulVec v)) i

def rateEnergy (v : Fin 4 → ℂ) : ℝ := (rateQuadratic v).re

/-- Subtract precisely the native lowest rate. This name does not identify
the resulting matrix with a spacetime Yang--Mills Hamiltonian. -/
def excitationRate : Matrix (Fin 4) (Fin 4) ℂ := compactRate - (1 / 2 : ℂ) • 1

def excitationEnergy (v : Fin 4 → ℂ) : ℝ := rateEnergy v - (1 / 2 : ℝ) * rankNorm v

theorem rateQuadratic_real (v : Fin 4 → ℂ) : (rateQuadratic v).im = 0 := by
  simp [rateQuadratic, rankGram, compactRate, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- The three squares are the three nonconstant weighted eigenmode pairings. -/
theorem floor_remainder (v : Fin 4 → ℂ) :
    rateEnergy v - (1 / 2 : ℝ) * rankNorm v =
      (1 / 5 : ℝ) * Complex.normSq (v 0 + v 1 - 2 * v 3) +
      (3 / 70 : ℝ) * Complex.normSq (3 * v 0 - 2 * v 1 - 5 * v 2 + 4 * v 3) +
      (6 / 35 : ℝ) * Complex.normSq (v 0 - 3 * v 1 + 3 * v 2 - v 3) := by
  rw [rankNorm_formula]
  simp [rateEnergy, rateQuadratic, rankGram, compactRate, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem half_floor (v : Fin 4 → ℂ) : (1 / 2 : ℝ) * rankNorm v ≤ rateEnergy v := by
  have h := floor_remainder v
  have h₁ := Complex.normSq_nonneg (v 0 + v 1 - 2 * v 3)
  have h₂ := Complex.normSq_nonneg (3 * v 0 - 2 * v 1 - 5 * v 2 + 4 * v 3)
  have h₃ := Complex.normSq_nonneg (v 0 - 3 * v 1 + 3 * v 2 - v 3)
  linarith

/-- Removing the constant mode raises the raw rate floor to one. -/
theorem excited_remainder (v : Fin 4 → ℂ) :
    rateEnergy v - rankNorm v + (1 / 20 : ℝ) * Complex.normSq (radialTrace v) =
      (3 / 140 : ℝ) * Complex.normSq (3 * v 0 - 2 * v 1 - 5 * v 2 + 4 * v 3) +
      (4 / 35 : ℝ) * Complex.normSq (v 0 - 3 * v 1 + 3 * v 2 - v 3) := by
  rw [rankNorm_formula]
  simp [rateEnergy, rateQuadratic, rankGram, compactRate, radialTrace,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem trace_zero_rate_floor (v : Fin 4 → ℂ) (hv : radialTrace v = 0) :
    rankNorm v ≤ rateEnergy v := by
  have h := excited_remainder v
  rw [hv] at h
  simp only [Complex.normSq_zero, mul_zero, add_zero] at h
  have h₂ := Complex.normSq_nonneg (3 * v 0 - 2 * v 1 - 5 * v 2 + 4 * v 3)
  have h₃ := Complex.normSq_nonneg (v 0 - 3 * v 1 + 3 * v 2 - v 3)
  linarith

/-- The half-unit excitation gap, derived on the original native carrier. -/
theorem half_excitation_gap (v : Fin 4 → ℂ) (hv : radialTrace v = 0) :
    (1 / 2 : ℝ) * rankNorm v ≤ excitationEnergy v := by
  have h := trace_zero_rate_floor v hv
  unfold excitationEnergy
  linarith

theorem excitation_quadratic (v : Fin 4 → ℂ) :
    (∑ i : Fin 4, star (v i) * (rankGram.mulVec (excitationRate.mulVec v)) i).re =
      excitationEnergy v := by
  rw [excitationEnergy, rankNorm_formula]
  simp [excitationRate, rateEnergy, rateQuadratic, rankGram, compactRate,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Reuse the existing intertwining, with its columns viewed as vectors. -/
theorem rate_on_existing_eigenvector (j : Fin 4) :
    compactRate.mulVec (fun i => radialEigenvectors i j) =
      (![1/2, 1, 3/2, 2] j : ℂ) • (fun i => radialEigenvectors i j) := by
  ext i
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j)
    compactRate_intertwining
  dsimp only at h
  rw [Matrix.mul_diagonal] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h

theorem half_floor_attained :
    let v : Fin 4 → ℂ := fun i => radialEigenvectors i 0
    rankNorm v = 10 ∧ rateEnergy v = 5 ∧ excitationRate.mulVec v = 0 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rankNorm_formula, radialEigenvectors, Complex.normSq_apply]
  · have h := floor_remainder (fun i => radialEigenvectors i 0)
    norm_num [radialEigenvectors, rankNorm_formula, Complex.normSq_apply] at h
    change rateEnergy (fun i => radialEigenvectors i 0) - 5 = 0 at h
    linarith
  · rw [excitationRate, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      rate_on_existing_eigenvector]
    simp

theorem half_excitation_gap_attained :
    let v : Fin 4 → ℂ := fun i => radialEigenvectors i 1
    radialTrace v = 0 ∧ rankNorm v = 5 / 2 ∧ excitationEnergy v = 5 / 4 ∧
      excitationRate.mulVec v = (1 / 2 : ℂ) • v := by
  dsimp
  refine ⟨gap_attained.1, gap_attained.2.1, ?_, ?_⟩
  · rw [excitationEnergy, floor_remainder]
    norm_num [radialEigenvectors, Complex.normSq_apply]
  · rw [excitationRate, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      rate_on_existing_eigenvector]
    norm_num
    module

/-- The original Casimir and the shifted native energy are different operators
with a precise polynomial relation, not interchangeable normalizations. -/
theorem casimir_of_excitationRate :
    radialMatrix = (4 : ℂ) • (excitationRate * excitationRate + excitationRate) := by
  rw [← compactRate_square]
  unfold excitationRate
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end YangMills.NativeRateGap
