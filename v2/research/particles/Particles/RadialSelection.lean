import HilbertPolya.NativeRadialSymbol
import Particles.GenerationAudit
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
The nonzero spectral sector of the existing compact radial symbol operator.
Its carrier is the range of that operator, not a stipulated three-dimensional
space. All coordinates below are checked against the actual upstream matrix
and eigenbasis. The resulting positive-root predicate is mathematical spectral
admissibility; no physical mass, generation, or lock function is identified.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Particles.RadialSelection
open Matrix HilbertPolya.NativeRadialSymbol
open scoped ComplexOrder

abbrev Ambient := Fin 4 → ℂ
abbrev Coordinates := Fin 3 → ℂ

def radial : Ambient →ₗ[ℂ] Ambient := radialMatrix.mulVecLin

/-- The actual nonzero spectral sector, defined without an eigenvalue list. -/
def positiveSector : Submodule ℂ Ambient := LinearMap.range radial

abbrev Positive := positiveSector

/-- The three retained columns of the calculated upstream eigenbasis. -/
def synthesisMatrix : Matrix (Fin 4) (Fin 3) ℂ :=
  fun i j => radialEigenvectors i j.succ

/-- The corresponding rows of the inverse of the calculated eigenbasis. -/
def analysisMatrix : Matrix (Fin 3) (Fin 4) ℂ :=
  !![2/5, 2/5, 0, -4/5;
    27/70, -9/35, -9/14, 18/35;
    4/35, -12/35, 12/35, -4/35]

def synthesis : Coordinates →ₗ[ℂ] Ambient := synthesisMatrix.mulVecLin
def analysis : Ambient →ₗ[ℂ] Coordinates := analysisMatrix.mulVecLin

/-- Positive Casimir values are the existing k(k+2) values for k=1,2,3. -/
def spectralValue (j : Fin 3) : ℝ := (j.val + 1) * (j.val + 3)

def positiveMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun j => (spectralValue j : ℂ))

private def inverseMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun j => (spectralValue j : ℂ)⁻¹)

theorem analysis_synthesis_matrix : analysisMatrix * synthesisMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [analysisMatrix, synthesisMatrix, radialEigenvectors,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ, Matrix.cons_val]

/-- This is the restriction calculation, not an assumed diagonal spectrum. -/
theorem radial_synthesis_matrix :
    radialMatrix * synthesisMatrix = synthesisMatrix * positiveMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [radialMatrix, synthesisMatrix, radialEigenvectors, positiveMatrix,
      spectralValue, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ,
      Fin.succ, Matrix.cons_val]

theorem synthesis_analysis_radial_matrix :
    synthesisMatrix * analysisMatrix * radialMatrix = radialMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [analysisMatrix, synthesisMatrix, radialEigenvectors, radialMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ]

private theorem radial_inverse_synthesis_matrix :
    radialMatrix * (synthesisMatrix * inverseMatrix) = synthesisMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [radialMatrix, synthesisMatrix, radialEigenvectors, inverseMatrix,
      spectralValue, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ,
      Fin.succ, Matrix.cons_val]

theorem analysis_synthesis (c : Coordinates) : analysis (synthesis c) = c := by
  change analysisMatrix.mulVec (synthesisMatrix.mulVec c) = c
  rw [Matrix.mulVec_mulVec, analysis_synthesis_matrix, Matrix.one_mulVec]

theorem synthesis_mem (c : Coordinates) : synthesis c ∈ positiveSector := by
  refine ⟨(synthesisMatrix * inverseMatrix).mulVec c, ?_⟩
  change radialMatrix.mulVec ((synthesisMatrix * inverseMatrix).mulVec c) =
    synthesisMatrix.mulVec c
  rw [Matrix.mulVec_mulVec, radial_inverse_synthesis_matrix]

theorem synthesis_analysis (v : Positive) : synthesis (analysis v.val) = v.val := by
  obtain ⟨w, hw⟩ := v.property
  change radialMatrix.mulVec w = v.val at hw
  rw [← hw]
  change synthesisMatrix.mulVec (analysisMatrix.mulVec (radialMatrix.mulVec w)) = _
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, synthesis_analysis_radial_matrix]

/-- Coordinates on the actual range, with both inverse identities proved. -/
def positiveCoordinates : Positive ≃ₗ[ℂ] Coordinates where
  toFun v := analysis v.val
  invFun c := ⟨synthesis c, synthesis_mem c⟩
  left_inv v := Subtype.ext (synthesis_analysis v)
  right_inv := analysis_synthesis
  map_add' v w := map_add analysis v.val w.val
  map_smul' z v := map_smul analysis z v.val

theorem positive_dimension : Module.finrank ℂ Positive = 3 := by
  rw [positiveCoordinates.finrank_eq]
  simp [Coordinates]

/-- Restriction of the actual radial operator to its invariant image. -/
def positiveRadial : Positive →ₗ[ℂ] Positive :=
  radial.restrict (fun v _ => ⟨v, rfl⟩)

theorem positiveRadial_synthesis (c : Coordinates) :
    positiveRadial (positiveCoordinates.symm c) =
      positiveCoordinates.symm (positiveMatrix.mulVec c) := by
  apply Subtype.ext
  change radialMatrix.mulVec (synthesisMatrix.mulVec c) =
    synthesisMatrix.mulVec (positiveMatrix.mulVec c)
  simp only [Matrix.mulVec_mulVec, radial_synthesis_matrix]

theorem positiveRadial_coordinates (v : Positive) :
    positiveCoordinates (positiveRadial v) =
      positiveMatrix.mulVec (positiveCoordinates v) := by
  obtain ⟨c, rfl⟩ := positiveCoordinates.symm.surjective v
  rw [positiveRadial_synthesis, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem positiveRadial_conjugation :
    positiveCoordinates.conj positiveRadial = positiveMatrix.mulVecLin := by
  apply LinearMap.ext
  intro c
  exact positiveRadial_coordinates (positiveCoordinates.symm c) |>.trans
    (congrArg positiveMatrix.mulVec (positiveCoordinates.apply_symm_apply c))

/-- The deleted eigenvector is the constant radial function, expressed in the
actual four degree-projection symbols; it is not the origin projector alone. -/
def zeroMode : Ambient := fun _ => 1

theorem zeroMode_jet : (∑ j : Fin 4, radialJet j) = (1 : PowerSeries ℂ) := by
  ext n
  by_cases hn : n < 4
  · interval_cases n <;>
      norm_num [radialJet, symbolCoefficients, Fin.sum_univ_succ]
  · have hn0 : n ≠ 0 := by omega
    simp [radialJet, hn, hn0, Fin.sum_univ_succ]

theorem radial_zeroMode : radial zeroMode = 0 := by
  ext i
  fin_cases i <;>
    norm_num [radial, zeroMode, radialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem zeroMode_ne_zero : zeroMode ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [zeroMode] at h0

theorem radial_kernel (v : Ambient) :
    radial v = 0 ↔ ∃ a : ℂ, v = a • zeroMode := by
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    norm_num [radial, radialMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.cons_val, Fin.succ, Matrix.cons_val_two,
      Matrix.cons_val_three, Fin.reduceFinMk] at h0 h1 h2
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp [zeroMode]
    · simp only [Pi.smul_apply, zeroMode, smul_eq_mul, mul_one]
      change v 1 = v 0
      simp only [Fin.reduceFinMk] at h0 h1 h2 ⊢
      linear_combination (-1/6 : ℂ) * h0
    · simp only [Pi.smul_apply, zeroMode, smul_eq_mul, mul_one]
      change v 2 = v 0
      simp only [Fin.reduceFinMk] at h0 h1 h2 ⊢
      linear_combination (-1/4 : ℂ) * h0 + (-1/6 : ℂ) * h1
    · simp only [Pi.smul_apply, zeroMode, smul_eq_mul, mul_one]
      change v 3 = v 0
      simp only [Fin.reduceFinMk] at h0 h1 h2 ⊢
      linear_combination (-1/3 : ℂ) * h0 + (-1/3 : ℂ) * h1 + (-1/4 : ℂ) * h2
  · rintro ⟨a, rfl⟩
    rw [map_smul, radial_zeroMode, smul_zero]

theorem radial_kernel_line : LinearMap.ker radial = Submodule.span ℂ {zeroMode} := by
  ext v
  rw [LinearMap.mem_ker, radial_kernel, Submodule.mem_span_singleton]
  exact exists_congr fun a => eq_comm

/-- The range is exactly the complement of the constant radial mode in the
inherited projection-rank metric, not an independently selected subspace. -/
theorem positiveSector_orthogonal (v : Ambient) :
    v ∈ positiveSector ↔ v 0 + 2 * v 1 + 3 * v 2 + 4 * v 3 = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    norm_num [radial, radialMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.cons_val, Fin.succ, Matrix.cons_val_two, Matrix.cons_val_three,
      Fin.reduceFinMk]
    ring
  · intro hv
    have he : synthesis (analysis v) = v := by
      ext i
      fin_cases i <;>
        norm_num [synthesis, analysis, analysisMatrix, synthesisMatrix,
          radialEigenvectors, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          Fin.succ, Matrix.cons_val, Fin.reduceFinMk] <;>
        simp only [Fin.reduceFinMk] at hv ⊢ <;>
        linear_combination (-1/10 : ℂ) * hv
    rw [← he]
    exact synthesis_mem (analysis v)

theorem zeroMode_not_mem_positive : zeroMode ∉ positiveSector := by
  intro h
  have ha : analysis zeroMode = 0 := by
    ext i
    fin_cases i <;>
      norm_num [analysis, analysisMatrix, zeroMode, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]
  have he := synthesis_analysis ⟨zeroMode, h⟩
  rw [ha, map_zero] at he
  exact zeroMode_ne_zero he.symm

/-- The restriction inherits the actual projection-rank metric (1,2,3,4). -/
def inheritedMetric : Matrix (Fin 3) (Fin 3) ℂ :=
  synthesisMatrix.conjTranspose * diagonal (![1,2,3,4] : Fin 4 → ℂ) * synthesisMatrix

theorem inheritedMetric_calculated :
    inheritedMetric = diagonal ![5/2,70/27,35/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inheritedMetric, synthesisMatrix, radialEigenvectors,
      Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ,
      Fin.succ, Matrix.cons_val, map_ofNat]

theorem inheritedMetric_positive : inheritedMetric.PosDef := by
  rw [inheritedMetric_calculated, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem positiveRadial_weighted_adjoint :
    positiveMatrix.conjTranspose * inheritedMetric = inheritedMetric * positiveMatrix := by
  rw [inheritedMetric_calculated]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [positiveMatrix, spectralValue, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ, map_ofNat]

/-- Characteristic polynomial of the restriction itself, not just a similar
list of numbers from another operator. -/
theorem positiveRadial_charpoly : positiveRadial.charpoly =
    (Polynomial.X - Polynomial.C 3) *
      (Polynomial.X - Polynomial.C 8) * (Polynomial.X - Polynomial.C 15) := by
  rw [← positiveCoordinates.charpoly_conj positiveRadial,
    positiveRadial_conjugation, Matrix.charpoly_mulVecLin,
    positiveMatrix, Matrix.charpoly_diagonal]
  norm_num [spectralValue, Fin.prod_univ_succ, Polynomial.C_ofNat]
  ring

theorem positiveRadial_complex_roots (z : ℂ) :
    positiveRadial.charpoly.eval z = 0 ↔ z = 3 ∨ z = 8 ∨ z = 15 := by
  rw [positiveRadial_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  tauto

/-- The real coordinate matrix of that same calculated restriction. -/
def realPositiveMatrix : Matrix (Fin 3) (Fin 3) ℝ := positiveMatrix.map Complex.re

theorem realPositiveMatrix_calculated :
    realPositiveMatrix = GenerationAudit.diagonalDepth 3 8 15 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realPositiveMatrix, positiveMatrix, spectralValue,
      GenerationAudit.diagonalDepth, Matrix.diagonal, Matrix.map_apply]

def characteristic (x : ℝ) : ℝ :=
  (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - realPositiveMatrix).det

theorem characteristic_eq (x : ℝ) :
    characteristic x = GenerationAudit.cubic 3 8 15 x := by
  rw [characteristic, realPositiveMatrix_calculated]
  exact GenerationAudit.characteristic_eq_cubic 3 8 15 x

theorem characteristic_is_actual (x : ℝ) :
    positiveRadial.charpoly.eval (x : ℂ) = (characteristic x : ℂ) := by
  rw [positiveRadial_charpoly, characteristic_eq]
  simp [GenerationAudit.cubic]

theorem characteristic_derivative (x : ℝ) :
    HasDerivAt characteristic (GenerationAudit.cubicSlope 3 8 15 x) x := by
  have h := (((hasDerivAt_id x).sub_const 3).mul
    ((hasDerivAt_id x).sub_const 8)).mul ((hasDerivAt_id x).sub_const 15)
  convert h using 1
  · funext t
    exact characteristic_eq t
  · simp only [GenerationAudit.cubicSlope, id_eq, Pi.mul_apply]
    ring

/-- Every premise of the generic root certificate is supplied for this actual
determinant, with positive spectral value as the only admissibility predicate. -/
theorem three_positive_roots :
    (∀ x, characteristic x = 0 ∧ 0 < x ↔ x ∈ ({3,8,15} : Finset ℝ)) ∧
      ({3,8,15} : Finset ℝ).card = 3 := by
  apply GenerationAudit.three_admissible_roots characteristic (fun x => 0 < x)
    3 8 15 1 (by norm_num)
  · intro x
    simpa using characteristic_eq x
  all_goals norm_num

theorem characteristic_roots (x : ℝ) :
    characteristic x = 0 ↔ x = 3 ∨ x = 8 ∨ x = 15 := by
  rw [characteristic_eq]
  exact GenerationAudit.cubic_roots 3 8 15 x

theorem every_root_positive_simple (x : ℝ) (hx : characteristic x = 0) :
    0 < x ∧ deriv characteristic x ≠ 0 := by
  rw [(characteristic_derivative x).deriv]
  rcases (characteristic_roots x).mp hx with h | h | h <;> subst x <;>
    norm_num [GenerationAudit.cubicSlope]

/-- Actual nonzero eigenvectors, supplied by the calculated synthesis. -/
def positiveEigenvector (j : Fin 3) : Positive :=
  positiveCoordinates.symm (Pi.single j 1)

theorem positiveEigenvector_ne_zero (j : Fin 3) : positiveEigenvector j ≠ 0 := by
  intro h
  have he := congrArg positiveCoordinates h
  have hj := congrFun he j
  simp [positiveEigenvector] at hj

theorem positiveEigenvector_eigen (j : Fin 3) :
    positiveRadial (positiveEigenvector j) = (spectralValue j : ℂ) • positiveEigenvector j := by
  apply positiveCoordinates.injective
  rw [positiveRadial_coordinates, map_smul]
  simp only [positiveEigenvector, LinearEquiv.apply_symm_apply,
    positiveMatrix, Matrix.diagonal_mulVec_single]
  ext i
  by_cases hi : i = j <;> simp [Pi.single_apply, hi]

theorem spectralValue_positive (j : Fin 3) : 0 < spectralValue j := by
  fin_cases j <;> norm_num [spectralValue]

theorem spectralValue_injective : Function.Injective spectralValue := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [spectralValue] at h

/-- Each computed eigenspace is precisely one actual synthesized line. -/
theorem positive_eigenline (j : Fin 3) (v : Positive) :
    positiveRadial v = (spectralValue j : ℂ) • v ↔
      ∃ a : ℂ, v = a • positiveEigenvector j := by
  constructor
  · intro hv
    have he := congrArg positiveCoordinates hv
    rw [positiveRadial_coordinates, map_smul] at he
    refine ⟨positiveCoordinates v j, ?_⟩
    apply positiveCoordinates.injective
    rw [map_smul]
    simp only [positiveEigenvector, LinearEquiv.apply_symm_apply]
    ext i
    by_cases hij : i = j
    · subst i
      simp
    · have hi := congrFun he i
      simp only [positiveMatrix, Matrix.mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul] at hi
      have hne : (spectralValue i : ℂ) - (spectralValue j : ℂ) ≠ 0 := by
        intro h
        exact hij (spectralValue_injective (Complex.ofReal_injective (sub_eq_zero.mp h)))
      have hc : positiveCoordinates v i = 0 := by
        apply (mul_eq_zero.mp (show ((spectralValue i : ℂ) - (spectralValue j : ℂ)) *
          positiveCoordinates v i = 0 by linear_combination hi)).resolve_left hne
      simp [hij, hc]
  · rintro ⟨a, rfl⟩
    rw [map_smul, positiveEigenvector_eigen, smul_smul, smul_smul, mul_comm]

theorem positive_eigenspace (j : Fin 3) :
    Module.End.eigenspace positiveRadial (spectralValue j : ℂ) =
      Submodule.span ℂ {positiveEigenvector j} := by
  ext v
  rw [Module.End.mem_eigenspace_iff, positive_eigenline, Submodule.mem_span_singleton]
  exact exists_congr fun a => eq_comm

theorem positive_eigenspace_dimension (j : Fin 3) :
    Module.finrank ℂ (Module.End.eigenspace positiveRadial (spectralValue j : ℂ)) = 1 := by
  rw [positive_eigenspace]
  exact finrank_span_singleton (positiveEigenvector_ne_zero j)

/-- The calculated compact square-root rate includes a positive zero-Casimir
rate. Subtracting this baseline is an operator gap, without a mass assignment. -/
def rateValue (k : Fin 4) : ℝ := (k.val + 1) / 2
def casimirValue (k : Fin 4) : ℝ := k.val * (k.val + 2)
def excessRate (k : Fin 4) : ℝ := rateValue k - 1/2

theorem actual_rate_column (k : Fin 4) :
    compactRate.mulVec (fun i => radialEigenvectors i k) =
      (rateValue k : ℂ) • (fun i => radialEigenvectors i k) := by
  ext i
  fin_cases i <;> fin_cases k <;>
    norm_num [compactRate, radialEigenvectors, rateValue,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem actual_casimir_column (k : Fin 4) :
    radialMatrix.mulVec (fun i => radialEigenvectors i k) =
      (casimirValue k : ℂ) • (fun i => radialEigenvectors i k) := by
  ext i
  fin_cases i <;> fin_cases k <;>
    norm_num [radialMatrix, radialEigenvectors, casimirValue,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem rate_casimir_relation (k : Fin 4) :
    4 * rateValue k ^ 2 - 1 = casimirValue k := by
  simp only [rateValue, casimirValue]
  ring

theorem rate_positive (k : Fin 4) : 0 < rateValue k := by
  fin_cases k <;> norm_num [rateValue]

theorem zero_casimir_iff (k : Fin 4) : casimirValue k = 0 ↔ k = 0 := by
  fin_cases k <;> norm_num [casimirValue]

theorem excessRate_zero_iff (k : Fin 4) : excessRate k = 0 ↔ casimirValue k = 0 := by
  fin_cases k <;> norm_num [excessRate, rateValue, casimirValue]

theorem zero_mode_rate : compactRate.mulVec zeroMode = (1/2 : ℂ) • zeroMode := by
  have he : (fun i => radialEigenvectors i 0) = zeroMode := by
    ext i
    fin_cases i <;> simp [radialEigenvectors, zeroMode]
  simpa [rateValue, he] using actual_rate_column 0

end Particles.RadialSelection
