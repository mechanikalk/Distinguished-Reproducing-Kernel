import HilbertPolya.NativeRadialSymbol
import HilbertPolya.GeneratorWeightedTrace

/-!
An exact restriction of the existing first-order response generator to the
four actual compact radial symbols. The graph map is injective, and maps each
compact eigenvector to the normalized formal response jet with the calculated
Casimir label. The degree rates agree exactly with the native section-readout
bases. Complex powers retain an independent exponent `t`.

The compact carrier here has four radial symbols (degrees zero through three),
not infinitely many compact sections. Its one-per-degree multiplicities differ
from the full ten-dimensional section representation. The intertwiner does not
identify the arbitrary complex-power exponent with the response Casimir label.

The source symbols belong to the actual packet proved reproductive by
`NativeRadialSymbol.fullPacket_specification`. Their invariance at every slot
is `NativeRadialSymbol.projection_symbol_history`; it holds for all successive
returns, not merely a chosen single-event evaluation. The positive compact
rate is self-adjoint in its calculated rank metric. Multiplying it by -i
does not preserve that compact self-adjointness convention.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.DualFaceScaleIdentification

open Matrix HilbertPolya.NativeRadialSymbol HilbertPolya.ResponseJet

/-- Synthesis of the scalar symbols of the actual degree projections. -/
def radialSynthesis : (Fin 4 → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun c := ∑ j : Fin 4, c j • radialJet j
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

/-- Every linear combination used in the graph is a combination of actual
coherent symbols retained by the full four-component return. -/
theorem synthesized_symbol_history (c : Fin 4 → ℂ)
    (z : Fin 2 → ℂ) (n : ℕ) :
    (∑ j : Fin 4, c j * CompactCubicCoherentSymbols.symbol (degreeProjection j)
      ((quarterLabel^[n]) z)) =
    ∑ j : Fin 4, c j * CompactCubicCoherentSymbols.symbol (degreeProjection j) z := by
  simp only [projection_symbol_history]

theorem radialSynthesis_injective : Function.Injective radialSynthesis := by
  intro c d h
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  have h2 := congrArg (PowerSeries.coeff 2) h
  have h3 := congrArg (PowerSeries.coeff 3) h
  simp [radialSynthesis, radialJet, symbolCoefficients, Fin.sum_univ_succ] at h0 h1 h2 h3
  ext j
  fin_cases j
  · exact h0
  · change c 1 = d 1
    linear_combination h0 + (1/3 : ℂ) * h1
  · change c 2 = d 2
    linear_combination h0 + (2/3 : ℂ) * h1 + (1/3 : ℂ) * h2
  · change c 3 = d 3
    linear_combination h0 + h1 + h2 + h3

/-- The differential Casimir and its calculated symbol matrix intertwine. -/
theorem radialSynthesis_casimir (c : Fin 4 → ℂ) :
    kernelResponseCasimir (radialSynthesis c) =
      radialSynthesis (radialMatrix.mulVec c) := by
  ext n
  change PowerSeries.coeff n (bandCasimir _) = _
  rw [coeff_bandCasimir]
  by_cases hn : n < 4
  · interval_cases n <;>
      simp [radialSynthesis, radialJet, symbolCoefficients, radialMatrix,
        dotProduct, Fin.sum_univ_succ] <;> ring
  · have hn' : ¬ n + 1 < 4 := by omega
    simp [radialSynthesis, radialJet, hn, hn', Fin.sum_univ_succ]

theorem compactRate_square_action (c : Fin 4 → ℂ) :
    (1/4 : ℂ) • (radialMatrix.mulVec c + c) =
      compactRate.mulVec (compactRate.mulVec c) := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M.mulVec c) compactRate_square
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] at h
  ext j
  have hj := congrFun h j
  change (1/4 : ℂ) * (radialMatrix.mulVec c j + c j) = _
  change (4 : ℂ) * (compactRate.mulVec (compactRate.mulVec c) j) - c j =
    radialMatrix.mulVec c j at hj
  linear_combination (-1/4 : ℂ) * hj

/-- The graph of the calculated positive compact square root, inside the
same two-component formal response carrier as `kernelScaleJet`. -/
def compactResponseGraph : (Fin 4 → ℂ) →ₗ[ℂ] KernelScaleJet :=
  radialSynthesis.prod (radialSynthesis.comp compactRate.mulVecLin)

theorem compactResponseGraph_injective : Function.Injective compactResponseGraph := by
  intro c d h
  exact radialSynthesis_injective (congrArg Prod.fst h)

/-- The operator connection: restriction to the compact graph gives the
actual compactRate, not just an equal list of squared eigenvalues. -/
theorem kernelScaleGenerator_compactGraph (c : Fin 4 → ℂ) :
    kernelScaleGenerator (compactResponseGraph c) =
      compactResponseGraph (compactRate.mulVec c) := by
  rw [kernelScaleGenerator_apply]
  apply Prod.ext
  · rfl
  · change (1/4 : ℂ) • (kernelResponseCasimir (radialSynthesis c) + radialSynthesis c) =
      radialSynthesis (compactRate.mulVec (compactRate.mulVec c))
    rw [radialSynthesis_casimir, ← map_add, ← map_smul, compactRate_square_action]

def compactRateValue (k : Fin 4) : ℂ := ((k.val + 1 : ℕ) : ℂ) / 2

def compactResponseLabel (k : Fin 4) : ℂ := ((k.val + 2 : ℕ) : ℂ) / 2

def radialEigenColumn (k : Fin 4) : Fin 4 → ℂ := fun j => radialEigenvectors j k

theorem compactRate_column (k : Fin 4) :
    compactRate.mulVec (radialEigenColumn k) = compactRateValue k • radialEigenColumn k := by
  ext j
  fin_cases j <;> fin_cases k <;>
    norm_num [compactRate, radialEigenColumn, radialEigenvectors, compactRateValue,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem response_label_half_shift (k : Fin 4) :
    compactResponseLabel k - 1/2 = compactRateValue k := by
  simp only [compactResponseLabel, compactRateValue, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

theorem response_label_casimir (k : Fin 4) :
    casimir (compactResponseLabel k) = (k.val : ℂ) * (k.val + 2) := by
  simp only [compactResponseLabel, casimir, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem radialEigenColumn_normalized (k : Fin 4) :
    PowerSeries.coeff 0 (radialSynthesis (radialEigenColumn k)) = 1 := by
  fin_cases k <;>
    norm_num [radialSynthesis, radialEigenColumn, radialEigenvectors, radialJet,
      symbolCoefficients, Fin.sum_univ_succ]

/-- The entire normalized first-order jet is identified, including its
second component and hence its sign of scale response. -/
theorem compactGraph_eq_kernelScaleJet (k : Fin 4) :
    compactResponseGraph (radialEigenColumn k) = kernelScaleJet (compactResponseLabel k) := by
  apply kernelScaleJet_unique
  · exact radialEigenColumn_normalized k
  · rw [kernelScaleGenerator_compactGraph, compactRate_column, map_smul,
      response_label_half_shift]

theorem radialSynthesis_eq_radialResponse (k : Fin 4) :
    radialSynthesis (radialEigenColumn k) = radialResponse (compactResponseLabel k) :=
  congrArg Prod.fst (compactGraph_eq_kernelScaleJet k)

/-- Literal equality with the previously calculated section degree base. -/
theorem compactRateValue_eq_numberValue (k : Fin 4) :
    compactRateValue k = ShiftedNumberMatching.numberValue (k.val, 0) := by
  simp [compactRateValue, ShiftedNumberMatching.numberValue]

/-- The readout exponent remains arbitrary; it is not the response label. -/
theorem compact_powerWeight (t : ℂ) (k : Fin 4) :
    compactRateValue k ^ (-t) = GeneratorWeightedTrace.powerWeight t k.val := rfl

theorem native_powerWeight (t : ℂ) (k : Fin 4) :
    GeneratorWeightedTrace.powerWeight t k.val =
      ShiftedNumberMatching.numberValue (k.val, 0) ^ (-t) := by
  rw [← compactRateValue_eq_numberValue]
  rfl

/-- Finite spectral powers transported by the calculated radial eigenbasis.
There are exactly four eigenvalues here, one per compact radial symbol. -/
def radialPowerReadout (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  radialEigenvectors * Matrix.diagonal (fun k => GeneratorWeightedTrace.powerWeight t k.val) *
    radialEigenvectors⁻¹

theorem radialPowerReadout_intertwining (t : ℂ) :
    radialPowerReadout t * radialEigenvectors =
      radialEigenvectors * Matrix.diagonal (fun k => GeneratorWeightedTrace.powerWeight t k.val) := by
  rw [radialPowerReadout, Matrix.mul_assoc, Matrix.nonsing_inv_mul]
  · exact Matrix.mul_one _
  · exact isUnit_iff_ne_zero.mpr radial_eigenvectors_det_ne_zero

theorem radialPowerReadout_neg_one : radialPowerReadout (-1) = compactRate := by
  have hdiag : Matrix.diagonal (fun k : Fin 4 => GeneratorWeightedTrace.powerWeight (-1) k.val) =
      Matrix.diagonal ![1/2, 1, 3/2, 2] := by
    congr 1
    funext k
    fin_cases k <;> norm_num [GeneratorWeightedTrace.powerWeight]
  rw [radialPowerReadout, hdiag, ← compactRate_intertwining, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv, Matrix.mul_one]
  exact isUnit_iff_ne_zero.mpr radial_eigenvectors_det_ne_zero

/-- This is the four-symbol radial trace. Full cubic section traces instead
carry the previously calculated multiplicities 1,2,3,4. -/
theorem radialPowerReadout_trace (t : ℂ) :
    (radialPowerReadout t).trace =
      ∑ k : Fin 4, GeneratorWeightedTrace.powerWeight t k.val := by
  rw [radialPowerReadout, Matrix.trace_mul_cycle]
  rw [Matrix.nonsing_inv_mul]
  · simp [Matrix.trace_diagonal]
  · exact isUnit_iff_ne_zero.mpr radial_eigenvectors_det_ne_zero

end HilbertPolya.DualFaceScaleIdentification
