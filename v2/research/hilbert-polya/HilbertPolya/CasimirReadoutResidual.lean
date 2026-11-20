import HilbertPolya.DualFaceScaleIdentification

/-!
The ordinary and alternating diagonal complex-power readouts, restricted to
the two diagonal degrees present in the actual compact cubic carrier.

Their spectral weights belong to Casimir degrees zero and two. Applying the
native power readout rescales those eigenvectors but does not turn their sum
into a single Casimir eigenvector. The exact two-coefficient residual below
holds for every exponent and every proposed Casimir eigenvalue. No scalar
trace condition, arithmetic completion, or additional datum premise is used.
-/

noncomputable section
namespace HilbertPolya.CasimirReadoutResidual

open Matrix HilbertPolya.NativeRadialSymbol HilbertPolya.DualFaceScaleIdentification
  HilbertPolya.GeneratorWeightedTrace

/-- The actual radial eigenvectors of degrees zero and two, synthesized in
the native projection-symbol coordinates. -/
def spectralPair (a b : ℂ) : Fin 4 → ℂ :=
  radialEigenvectors.mulVec ![a, 0, b, 0]

theorem spectralPair_eq_zero_iff (a b : ℂ) :
    spectralPair a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num [spectralPair, radialEigenvectors, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] at h0 h1
    constructor
    · linear_combination (1 / 4 : ℂ) * h0 + (3 / 4 : ℂ) * h1
    · linear_combination (3 / 4 : ℂ) * h0 - (3 / 4 : ℂ) * h1
  · rintro ⟨rfl, rfl⟩
    ext i
    simp [spectralPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The full vector residual retains the two different Casimir eigenvalues,
even when a scalar sum of the spectral coefficients cancels. -/
theorem spectralPair_residual (a b mu : ℂ) :
    radialMatrix.mulVec (spectralPair a b) - mu • spectralPair a b =
      spectralPair (-mu * a) ((8 - mu) * b) := by
  ext i
  fin_cases i <;>
    norm_num [spectralPair, radialMatrix, radialEigenvectors, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

theorem spectralPair_eigen_iff (a b mu : ℂ) :
    radialMatrix.mulVec (spectralPair a b) = mu • spectralPair a b ↔
      -mu * a = 0 ∧ (8 - mu) * b = 0 := by
  rw [← sub_eq_zero, spectralPair_residual, spectralPair_eq_zero_iff]

theorem spectralPair_not_eigen (a b mu : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    radialMatrix.mulVec (spectralPair a b) ≠ mu • spectralPair a b := by
  intro h
  obtain ⟨h0, h2⟩ := (spectralPair_eigen_iff a b mu).mp h
  have hm : mu = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right ha)
  have he := (mul_eq_zero.mp h2).resolve_right hb
  rw [hm] at he
  norm_num at he

/-- This is the existing native matrix power readout acting on the same
pair, rather than a new operator with an imposed spectral interpretation. -/
theorem radialPowerReadout_spectralPair (s a b : ℂ) :
    (radialPowerReadout s).mulVec (spectralPair a b) =
      spectralPair (powerWeight s 0 * a) (powerWeight s 2 * b) := by
  unfold spectralPair
  rw [Matrix.mulVec_mulVec, radialPowerReadout_intertwining,
    ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- The alternating sign is the one in the diagonal section readout. Here
it is a coefficient choice in the radial eigenbasis; it is not a claim that
the quarter return negates a radial symbol (those symbols are invariant). -/
def diagonalReadoutVector (alternating : Bool) (s : ℂ) : Fin 4 → ℂ :=
  spectralPair (powerWeight s 0)
    (if alternating then -powerWeight s 2 else powerWeight s 2)

theorem diagonalReadoutVector_from_native (alternating : Bool) (s : ℂ) :
    (radialPowerReadout s).mulVec
        (spectralPair 1 (if alternating then -1 else 1)) =
      diagonalReadoutVector alternating s := by
  rw [radialPowerReadout_spectralPair]
  cases alternating <;> simp [diagonalReadoutVector]

/-- The two bases are exactly the shifted-number values of the diagonal
section modes `(0,0)` and `(1,1)`. -/
theorem diagonal_weights (s : ℂ) :
    powerWeight s 0 = (ShiftedNumberMatching.numberValue (0, 0)) ^ (-s) ∧
      powerWeight s 2 = (ShiftedNumberMatching.numberValue (1, 1)) ^ (-s) := by
  norm_num [powerWeight, ShiftedNumberMatching.numberValue]

theorem diagonalReadoutVector_residual (alternating : Bool) (s mu : ℂ) :
    radialMatrix.mulVec (diagonalReadoutVector alternating s) -
        mu • diagonalReadoutVector alternating s =
      spectralPair (-mu * powerWeight s 0)
        ((8 - mu) * (if alternating then -powerWeight s 2 else powerWeight s 2)) :=
  spectralPair_residual _ _ _

theorem diagonalReadoutVector_not_eigen (alternating : Bool) (s mu : ℂ) :
    radialMatrix.mulVec (diagonalReadoutVector alternating s) ≠
      mu • diagonalReadoutVector alternating s := by
  apply spectralPair_not_eigen
  · apply Complex.cpow_ne_zero_iff.mpr
    left
    norm_num [powerWeight]
  · have h : powerWeight s 2 ≠ 0 := by
      apply Complex.cpow_ne_zero_iff.mpr
      left
      norm_num [powerWeight]
    cases alternating <;> simpa using h

/-- In particular, using the readout exponent itself as a Casimir parameter
does not make either sign choice an eigenmode. -/
theorem diagonalReadoutVector_not_casimir_mode (alternating : Bool) (s : ℂ) :
    radialMatrix.mulVec (diagonalReadoutVector alternating s) ≠
      ResponseJet.casimir s • diagonalReadoutVector alternating s :=
  diagonalReadoutVector_not_eigen alternating s _

end HilbertPolya.CasimirReadoutResidual
