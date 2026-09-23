import ArithmeticKernelReturn

/-! Characteristic factors calculated from the existing kernel response jet.
No arithmetic zeros are used to define the band matrix or its determinant.
The final geometric tests do not identify a discrete global spectrum. -/

namespace CompactDualSpectrum

open CompactDualKernelRoot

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

/-- Every root of this band factor passes the same signed-kernel test. -/
theorem responseBandCharacteristic_root_dual_preservation (tau : ℝ) (s : ℂ)
    (hroot : responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2) s = 0)
    (eps : ℤ) (t : ℝ) :
    arithmeticCoordinatePullback eps s t (signedKernel eps) = signedKernel eps := by
  apply arithmeticCoordinatePullback_signedKernel_of_line
  rcases (responseBandCharacteristic_roots tau s).mp hroot with h | h
  · simp [h]
  · simp [h]

/-- The geometric constraint is exactly the existence of a real band
characteristic root; it has not yet selected a discrete set of such bands. -/
theorem dual_preservation_iff_band_characteristic_root (s : ℂ) {t : ℝ}
    (ht : t ≠ 0) :
    (arithmeticCoordinatePullback (-1) s t (signedKernel (-1)) = signedKernel (-1) ∧
      arithmeticCoordinatePullback 1 s t (signedKernel 1) = signedKernel 1) ↔
    ∃ tau : ℝ, responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2) s = 0 := by
  rw [arithmeticCoordinatePullback_dual_preservation_iff s ht,
    arithmeticChartAction_overlap_preserved_iff s ht]
  constructor
  · intro hs
    refine ⟨s.im, (responseBandCharacteristic_roots s.im s).mpr (Or.inl ?_)⟩
    apply Complex.ext <;> simp [hs]
  · rintro ⟨tau, h⟩
    rcases (responseBandCharacteristic_roots tau s).mp h with h | h
    · simp [h]
    · simp [h]

/-- The constraints retain every real frequency at this local level.
This does not identify those frequencies with arithmetic zeros. -/
theorem responseBandCharacteristic_every_real_frequency (tau : ℝ) :
    let s : ℂ := 1 / 2 + (tau : ℂ) * Complex.I
    responseBandCharacteristic (-1 - 4 * (tau : ℂ) ^ 2) s = 0 ∧
      ∀ eps : ℤ, ∀ t : ℝ,
        arithmeticCoordinatePullback eps s t (signedKernel eps) = signedKernel eps := by
  dsimp only
  have h := (responseBandCharacteristic_roots tau _).mpr (Or.inl rfl)
  exact ⟨h, fun eps t => responseBandCharacteristic_root_dual_preservation tau _ h eps t⟩

/-- A finite collection of genuine band factors has only their band roots.
The list of frequencies is explicit input, not a recovered arithmetic spectrum. -/
theorem responseBandCharacteristic_finite_roots (n : ℕ) (tau : Fin n → ℝ) (s : ℂ) :
    (∏ j, responseBandCharacteristic (-1 - 4 * (tau j : ℂ) ^ 2) s) = 0 ↔
      ∃ j, s = (1 / 2 : ℂ) + (tau j : ℂ) * Complex.I ∨
        s = (1 / 2 : ℂ) - (tau j : ℂ) * Complex.I := by
  simp [Finset.prod_eq_zero_iff, responseBandCharacteristic_roots]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kernelScaleGenerator_on_band
#print axioms CompactDualSpectrum.responseBandMatrix_action
#print axioms CompactDualSpectrum.responseBand_embedding_injective
#print axioms CompactDualSpectrum.responseBandCharacteristic_formula
#print axioms CompactDualSpectrum.responseBandCharacteristic_casimir
#print axioms CompactDualSpectrum.responseBandCharacteristic_zero_iff
#print axioms CompactDualSpectrum.responseBandCharacteristic_roots
#print axioms CompactDualSpectrum.responseBandCharacteristic_root_dual_preservation
#print axioms CompactDualSpectrum.dual_preservation_iff_band_characteristic_root
#print axioms CompactDualSpectrum.responseBandCharacteristic_every_real_frequency
#print axioms CompactDualSpectrum.responseBandCharacteristic_finite_roots
