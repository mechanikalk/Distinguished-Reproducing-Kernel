import Drk.Papers.NoFreeParameters.CompactCubicTransport
import Drk.Papers.NoFreeParameters.ProjectiveKernelTransport

/-!
The determinant-normalized projective lift of the actual axis quarter input
acts on the complete compact cubic carrier as i times its unweighted pullback.
The constant section therefore moves as well. The coefficient weights are
i*(-i)^b with multiplicities 4,3,2,1. The full trace is 2+2i and the inverse
trace is 2-2i, excluding complex-linear inverse conjugacy.
Combining the first and second trace moments excludes every nonzero constant
scalar twist of the unweighted input, independently of this normalization.

The projective connection is calculated for every determinant-one block lift
of the same affine quarter; no choice of cube root affects the result. This
does not identify an arbitrary candidate input with that affine action. It
also does not exclude a merely real-linear or conjugate-linear inverter, and
does not reuse the unweighted action's odd-eigenline square obstruction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicWeightedQuarter

open CompactCubicSections CompactCubicTransport KernelSectionTransport
open ActualPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle)

/-- Multiply the entire actual quarter representation by its line weight i. -/
-- Review role: SUPPORT | CompactCubicWeightedQuarter.coefficientWeighted
def coefficientWeighted : (Fin 10 → ℂ) ≃ₗ[ℂ] (Fin 10 → ℂ) where
  toFun c := Complex.I • coefficientQuarter c
  invFun c := (-Complex.I) • coefficientQuarter.symm c
  left_inv c := by simp [map_smul, smul_smul]
  right_inv c := by simp [map_smul, smul_smul]
  map_add' c d := by simp [map_add, smul_add]
  map_smul' a c := by
    change Complex.I • coefficientQuarter (a • c) = a • (Complex.I • coefficientQuarter c)
    rw [map_smul, smul_comm Complex.I a]

/-- The weighted action on the full, already derived compact carrier. -/
-- Review role: SUPPORT | CompactCubicWeightedQuarter.weightedInput
def weightedInput : sectionSpace ≃ₗ[ℂ] sectionSpace :=
  coordinateEquiv.symm.trans (coefficientWeighted.trans coordinateEquiv)

-- Review role: MAIN | CompactCubicWeightedQuarter.weightedInput_eq_smul
theorem weightedInput_eq_smul (f : sectionSpace) :
    weightedInput f = Complex.I • quarterInput f := by
  change coordinateEquiv (Complex.I • coefficientQuarter (coordinateEquiv.symm f)) =
    Complex.I • coordinateEquiv (coefficientQuarter (coordinateEquiv.symm f))
  exact coordinateEquiv.map_smul _ _

-- Review role: BRIDGE | CompactCubicWeightedQuarter.weightedInput_inverse_eq_smul
theorem weightedInput_inverse_eq_smul (f : sectionSpace) :
    weightedInput.symm f = (-Complex.I) • quarterInput.symm f := by
  change coordinateEquiv ((-Complex.I) • coefficientQuarter.symm (coordinateEquiv.symm f)) =
    (-Complex.I) • coordinateEquiv (coefficientQuarter.symm (coordinateEquiv.symm f))
  exact coordinateEquiv.map_smul _ _

/-- The literal function law is the existing weighted section action. -/
-- Review role: MAIN | CompactCubicWeightedQuarter.weightedInput_eq_weightedAction
theorem weightedInput_eq_weightedAction (f : sectionSpace) :
    (weightedInput f : Vec → ℂ) =
      weightedAction Complex.I
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (f : Vec → ℂ) := by
  rw [weightedInput_eq_smul]
  change Complex.I • (quarterInput f : Vec → ℂ) = _
  rw [quarterInput_eq_pullback]
  rfl

/-- Exact normalization for any determinant-one block lift of the same affine
axis quarter. The inverse block has multiplier lam^-3=i, derived from its
determinant condition rather than assigned independently. -/
-- Review role: MAIN | CompactCubicWeightedQuarter.det_normalized_chartPullback
theorem det_normalized_chartPullback (lam : ℂ)
    (hdet : (IntrinsicDeterminantLine.carrier
      (lam • (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ)) lam).det = 1)
    (f : sectionSpace) :
    ProjectiveKernelTransport.chartPullback true 3
      (IntrinsicDeterminantLine.carrier
        (lam⁻¹ • (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose)
        lam⁻¹) (f : Vec → ℂ) = (weightedInput f : Vec → ℂ) := by
  have hlam : lam ≠ 0 :=
    IntrinsicDeterminantLine.line_ne_zero_of_carrier_det_one _ lam hdet
  have ht : IntrinsicDeterminantLine.tangent
      (lam • (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ)) lam =
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [IntrinsicDeterminantLine.tangent, smul_smul, hlam]
  have hchar := IntrinsicDeterminantLine.character_of_carrier_det_one _ lam hdet
  have hi : (lam⁻¹) ^ 3 = Complex.I := by
    change (IntrinsicDeterminantLine.tangent
      (lam • (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ)) lam).det =
        (lam⁻¹) ^ (Fintype.card (Fin 2) + 1) at hchar
    rw [ht] at hchar
    simpa [axisEmbedding, QuaternionicPhaseEmbedding.iCircle, Matrix.det_fin_two] using hchar.symm
  rw [ProjectiveKernelTransport.stabilizer_chartPullback,
    weightedInput_eq_weightedAction]
  have hti : (IntrinsicDeterminantLine.tangent
      (lam⁻¹ • (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose)
      lam⁻¹).conjTranspose = (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [IntrinsicDeterminantLine.tangent, smul_smul, hlam]
  simp only [ProjectiveKernelTransport.sectionMultiplier, ite_true, hi, hti]

-- Review role: MAIN | CompactCubicWeightedQuarter.coefficientWeighted_trace
theorem coefficientWeighted_trace :
    LinearMap.trace ℂ (Fin 10 → ℂ) coefficientWeighted.toLinearMap =
      2 + 2 * Complex.I := by
  have h : coefficientWeighted.toLinearMap = Complex.I • coefficientQuarter.toLinearMap := rfl
  rw [h, map_smul, coefficientQuarter_trace]
  apply Complex.ext <;> norm_num [smul_eq_mul, Complex.mul_re, Complex.mul_im]

-- Review role: MAIN | CompactCubicWeightedQuarter.coefficientWeighted_inverse_trace
theorem coefficientWeighted_inverse_trace :
    LinearMap.trace ℂ (Fin 10 → ℂ) coefficientWeighted.symm.toLinearMap =
      2 - 2 * Complex.I := by
  have h : coefficientWeighted.symm.toLinearMap =
      (-Complex.I) • coefficientQuarter.symm.toLinearMap := rfl
  rw [h, map_smul, coefficientQuarter_inverse_trace]
  apply Complex.ext <;> norm_num [smul_eq_mul, Complex.mul_re, Complex.mul_im]

-- Review role: MAIN | CompactCubicWeightedQuarter.weightedInput_trace
theorem weightedInput_trace :
    LinearMap.trace ℂ sectionSpace weightedInput.toLinearMap = 2 + 2 * Complex.I := by
  change LinearMap.trace ℂ sectionSpace
    (coordinateEquiv.conj coefficientWeighted.toLinearMap) = _
  rw [LinearMap.trace_conj', coefficientWeighted_trace]

-- Review role: MAIN | CompactCubicWeightedQuarter.weightedInput_inverse_trace
theorem weightedInput_inverse_trace :
    LinearMap.trace ℂ sectionSpace weightedInput.symm.toLinearMap = 2 - 2 * Complex.I := by
  change LinearMap.trace ℂ sectionSpace
    (coordinateEquiv.conj coefficientWeighted.symm.toLinearMap) = _
  rw [LinearMap.trace_conj', coefficientWeighted_inverse_trace]

/-- The weighted INPUT still has no complex-linear inverse conjugator on its
full carrier. A separate argument is needed to select the scalar category. -/
-- Review role: MAIN | CompactCubicWeightedQuarter.no_inverting_conjugator
theorem no_inverting_conjugator (J : sectionSpace ≃ₗ[ℂ] sectionSpace)
    (h : J.conj weightedInput.toLinearMap = weightedInput.symm.toLinearMap) : False := by
  have ht := congrArg (LinearMap.trace ℂ sectionSpace) h
  rw [LinearMap.trace_conj', weightedInput_trace, weightedInput_inverse_trace] at ht
  have hi := congrArg Complex.im ht
  norm_num at hi

/-- The second trace moment of the unweighted actual input, calculated on
all ten coefficients, is unchanged under inversion. -/
-- Review role: MAIN | CompactCubicWeightedQuarter.quarterInput_square_trace
theorem quarterInput_square_trace :
    LinearMap.trace ℂ sectionSpace
      (quarterInput.toLinearMap.comp quarterInput.toLinearMap) = 2 := by
  change LinearMap.trace ℂ sectionSpace
    ((coordinateEquiv.conj coefficientQuarter.toLinearMap).comp
      (coordinateEquiv.conj coefficientQuarter.toLinearMap)) = _
  rw [← LinearEquiv.conj_comp, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 10))]
  norm_num [Matrix.trace, LinearMap.toMatrix_apply, coefficientQuarter,
    Fin.sum_univ_succ, secondDegree, Pi.basisFun_apply, pow_succ]

-- Review role: BRIDGE | CompactCubicWeightedQuarter.quarterInput_inverse_square_trace
theorem quarterInput_inverse_square_trace :
    LinearMap.trace ℂ sectionSpace
      (quarterInput.symm.toLinearMap.comp quarterInput.symm.toLinearMap) = 2 := by
  change LinearMap.trace ℂ sectionSpace
    ((coordinateEquiv.conj coefficientQuarter.symm.toLinearMap).comp
      (coordinateEquiv.conj coefficientQuarter.symm.toLinearMap)) = _
  rw [← LinearEquiv.conj_comp, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 10))]
  norm_num [Matrix.trace, LinearMap.toMatrix_apply, coefficientQuarter,
    Fin.sum_univ_succ, secondDegree, Pi.basisFun_apply, pow_succ]

/-- No nonzero CONSTANT scalar twist of this full input representation admits
a complex-linear inverse conjugator. The first trace moment would require
c^2=i; the second would require c^4=1. Thus the obstruction does not depend
on choosing the projective multiplier i. No point-dependent twist is tested. -/
-- Review role: MAIN | CompactCubicWeightedQuarter.no_constant_weight_inverter
theorem no_constant_weight_inverter (c : ℂ) (hc : c ≠ 0)
    (J : sectionSpace ≃ₗ[ℂ] sectionSpace)
    (h : J.conj (c • quarterInput.toLinearMap) =
      c⁻¹ • quarterInput.symm.toLinearMap) : False := by
  have ht := congrArg (LinearMap.trace ℂ sectionSpace) h
  rw [LinearMap.trace_conj', map_smul, map_smul,
    quarterInput_trace, quarterInput_inverse_trace] at ht
  change c * (2 - 2 * Complex.I) = c⁻¹ * (2 + 2 * Complex.I) at ht
  have hcc : (c * c) * (2 - 2 * Complex.I) = 2 + 2 * Complex.I := by
    calc
      _ = c * (c * (2 - 2 * Complex.I)) := by ring
      _ = c * (c⁻¹ * (2 + 2 * Complex.I)) := congrArg (c * ·) ht
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hc2 : c ^ 2 = Complex.I := by
    apply mul_right_cancel₀ (show (2 - 2 * Complex.I : ℂ) ≠ 0 by
      intro hz
      have hr := congrArg Complex.re hz
      norm_num at hr)
    rw [pow_two, hcc]
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
  have hh := congrArg (fun L : sectionSpace →ₗ[ℂ] sectionSpace => L.comp L) h
  dsimp only at hh
  rw [← LinearEquiv.conj_comp] at hh
  have ht2 := congrArg (LinearMap.trace ℂ sectionSpace) hh
  rw [LinearMap.trace_conj'] at ht2
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_two,
    map_smul, quarterInput_square_trace, quarterInput_inverse_square_trace,
    smul_eq_mul] at ht2
  have hpow : c ^ 2 = c⁻¹ ^ 2 := mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ht2
  have hfour : c ^ 2 * c ^ 2 = 1 := by
    calc
      _ = c ^ 2 * c⁻¹ ^ 2 := congrArg (c ^ 2 * ·) hpow
      _ = (c * c⁻¹) ^ 2 := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hc]; norm_num
  rw [hc2, Complex.I_mul_I] at hfour
  norm_num at hfour

end Drk.FPL.CompactCubicWeightedQuarter
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
