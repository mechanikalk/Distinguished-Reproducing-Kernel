import Drk.Papers.NoFreeParameters.CompactCubicSections
import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Mathlib.LinearAlgebra.Trace

/-!
The actual quarter-phase INPUT transport acts on the entire compact cubic
section space, whose dimension is ten. Its function action is the existing
unweighted pullback by axisEmbedding iCircle, not the shared successor return.
The coefficient action is diagonal with eigenvalues (-i)^b. Its trace differs
from the trace of its inverse, so no complex-linear change of coordinates on
this full section space can conjugate the input transport to its inverse.

This is a conditional obstruction to representing a candidate's inversion
relation by this same compact input action. It does not identify an arbitrary
candidate transport with that action, nor assert invariance of a compact sector
inside a larger representation, nor exclude every H/O reproductive candidate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicTransport

open CompactCubicSections KernelSectionTransport ActualPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle)

/-- Coefficient action of the actual unweighted quarter-input pullback. -/
-- Review role: SUPPORT | CompactCubicTransport.coefficientQuarter
def coefficientQuarter : (Fin 10 → ℂ) ≃ₗ[ℂ] (Fin 10 → ℂ) where
  toFun c i := (-Complex.I) ^ secondDegree i * c i
  invFun c i := Complex.I ^ secondDegree i * c i
  left_inv c := by
    funext i
    dsimp
    rw [← mul_assoc, ← mul_pow]
    norm_num
  right_inv c := by
    funext i
    dsimp
    rw [← mul_assoc, ← mul_pow]
    norm_num
  map_add' c d := by ext i; exact mul_add _ _ _
  map_smul' a c := by
    ext i
    change (-Complex.I) ^ secondDegree i * (a * c i) =
      a * ((-Complex.I) ^ secondDegree i * c i)
    ring

/-- The same action, now on the entire compact section carrier. -/
-- Review role: SUPPORT | CompactCubicTransport.quarterInput
def quarterInput : sectionSpace ≃ₗ[ℂ] sectionSpace :=
  coordinateEquiv.symm.trans (coefficientQuarter.trans coordinateEquiv)

/-- Identification with the existing actual compact section carrier. -/
-- Review role: SUPPORT | CompactCubicTransport.actualCarrierEquiv
def actualCarrierEquiv : sectionSpace ≃ₗ[ℂ] GlobalReturnSuccessor.sectionSpan true :=
  LinearEquiv.ofEq _ _ kernel_sections_span_eq.symm

/-- The inverse-pullback convention rotates the second affine coordinate by -i. -/
-- Review role: BRIDGE | CompactCubicTransport.pullback_monomial
theorem pullback_monomial (i : Fin 10) :
    pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (monomial i) =
      (-Complex.I) ^ secondDegree i • monomial i := by
  ext z
  simp [pullback, monomial, axisEmbedding, QuaternionicPhaseEmbedding.iCircle,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

/-- The calculated pullback acts on every cubic polynomial, retaining all ten
coefficients rather than selecting a two-dimensional subspace. -/
-- Review role: MAIN | CompactCubicTransport.pullback_synthesis
theorem pullback_synthesis (c : Fin 10 → ℂ) :
    pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (synthesis c) =
      synthesis (coefficientQuarter c) := by
  ext z
  change (∑ i, c i * monomial i
      ((axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z)) = _
  rw [synthesis_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hm := congrFun (pullback_monomial i) z
  change monomial i
    ((axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z) =
      (-Complex.I) ^ secondDegree i * monomial i z at hm
  rw [hm]
  change c i * ((-Complex.I) ^ secondDegree i * monomial i z) =
    ((-Complex.I) ^ secondDegree i * c i) * monomial i z
  ring

/-- The full carrier automorphism is exactly the existing actual section
pullback, as an equality of functions on the affine chart. -/
-- Review role: MAIN | CompactCubicTransport.quarterInput_eq_pullback
theorem quarterInput_eq_pullback (f : sectionSpace) :
    (quarterInput f : Vec → ℂ) =
      pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (f : Vec → ℂ) := by
  obtain ⟨c, rfl⟩ := coordinateEquiv.surjective f
  simp only [quarterInput, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change synthesis (coefficientQuarter c) =
    pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (synthesis c)
  exact (pullback_synthesis c).symm

/-- The full ten-dimensional action agrees with the actual constructor's
sectionTransport on every section in its compact carrier. -/
-- Review role: MAIN | CompactCubicTransport.quarterInput_eq_sectionTransport
theorem quarterInput_eq_sectionTransport (f : sectionSpace) :
    actualCarrierEquiv (quarterInput f) =
      GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) (actualCarrierEquiv f) := by
  apply Subtype.ext
  exact quarterInput_eq_pullback f

/-- The inverse carrier action is the actual pullback by the inverse input
matrix, with no independently assigned inverse representation. -/
-- Review role: BRIDGE | CompactCubicTransport.quarterInput_inverse_eq_pullback
theorem quarterInput_inverse_eq_pullback (f : sectionSpace) :
    (quarterInput.symm f : Vec → ℂ) =
      pullback (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
        (f : Vec → ℂ) := by
  ext z
  have h := congrFun (quarterInput_eq_pullback (quarterInput.symm f))
    ((axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
  have hU : (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (axisEmbedding iCircle).property.1
  simpa only [LinearEquiv.apply_symm_apply, pullback, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec, Matrix.conjTranspose_conjTranspose] using h.symm

/-- The inverse agrees on the constructor's actual section carrier as well. -/
-- Review role: BRIDGE | CompactCubicTransport.quarterInput_inverse_eq_sectionTransport
theorem quarterInput_inverse_eq_sectionTransport (f : sectionSpace) :
    actualCarrierEquiv (quarterInput.symm f) =
      GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
        (actualCarrierEquiv f) := by
  apply Subtype.ext
  exact quarterInput_inverse_eq_pullback f

/-- The entire coefficient matrix is diagonal, with its calculated eigenvalue
on each of the ten monomials. -/
-- Review role: BRIDGE | CompactCubicTransport.coefficientQuarter_matrix
theorem coefficientQuarter_matrix :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 10)) (Pi.basisFun ℂ (Fin 10))
      coefficientQuarter.toLinearMap =
        Matrix.diagonal (fun i => (-Complex.I) ^ secondDegree i) := by
  ext i j
  simp [coefficientQuarter, Matrix.diagonal_apply, Pi.single_apply, mul_ite]

/-- The ten-dimensional coefficient determinant is -1, distinct from the
label-matrix determinant i. The trace supplies the inverse-conjugacy obstruction. -/
-- Review role: BRIDGE | CompactCubicTransport.coefficientQuarter_matrix_det
theorem coefficientQuarter_matrix_det :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 10)) (Pi.basisFun ℂ (Fin 10))
      coefficientQuarter.toLinearMap).det = -1 := by
  rw [coefficientQuarter_matrix, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ, secondDegree, pow_succ]

/-- The coefficient trace uses the ten cubic monomials, with multiplicities
4,3,2,1 for powers b=0,1,2,3 respectively. -/
-- Review role: MAIN | CompactCubicTransport.coefficientQuarter_trace
theorem coefficientQuarter_trace :
    LinearMap.trace ℂ (Fin 10 → ℂ) coefficientQuarter.toLinearMap = 2 - 2 * Complex.I := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 10))]
  norm_num [Matrix.trace, LinearMap.toMatrix_apply, coefficientQuarter,
    Fin.sum_univ_succ, secondDegree, Pi.basisFun_apply, pow_succ]
  ring

/-- The inverse coefficient action has the conjugate, unequal trace. -/
-- Review role: MAIN | CompactCubicTransport.coefficientQuarter_inverse_trace
theorem coefficientQuarter_inverse_trace :
    LinearMap.trace ℂ (Fin 10 → ℂ) coefficientQuarter.symm.toLinearMap =
      2 + 2 * Complex.I := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 10))]
  norm_num [Matrix.trace, LinearMap.toMatrix_apply, coefficientQuarter,
    Fin.sum_univ_succ, secondDegree, Pi.basisFun_apply]
  ring

/-- Intrinsic trace of the actual quarter input on the full compact carrier. -/
-- Review role: MAIN | CompactCubicTransport.quarterInput_trace
theorem quarterInput_trace :
    LinearMap.trace ℂ sectionSpace quarterInput.toLinearMap = 2 - 2 * Complex.I := by
  change LinearMap.trace ℂ sectionSpace
    (coordinateEquiv.conj coefficientQuarter.toLinearMap) = _
  rw [LinearMap.trace_conj', coefficientQuarter_trace]

/-- Intrinsic trace of the inverse actual input on the same full carrier. -/
-- Review role: MAIN | CompactCubicTransport.quarterInput_inverse_trace
theorem quarterInput_inverse_trace :
    LinearMap.trace ℂ sectionSpace quarterInput.symm.toLinearMap = 2 + 2 * Complex.I := by
  change LinearMap.trace ℂ sectionSpace
    (coordinateEquiv.conj coefficientQuarter.symm.toLinearMap) = _
  rw [LinearMap.trace_conj', coefficientQuarter_inverse_trace]

/-- No invertible complex-linear map on the entire compact cubic carrier
conjugates the actual quarter input to its inverse. -/
-- Review role: MAIN | CompactCubicTransport.no_inverting_conjugator
theorem no_inverting_conjugator (J : sectionSpace ≃ₗ[ℂ] sectionSpace)
    (h : J.conj quarterInput.toLinearMap = quarterInput.symm.toLinearMap) : False := by
  have ht := congrArg (LinearMap.trace ℂ sectionSpace) h
  rw [LinearMap.trace_conj', quarterInput_trace, quarterInput_inverse_trace] at ht
  have hi := congrArg Complex.im ht
  norm_num at hi

/-- Direct endpoint on the existing constructor's FULL compact section
carrier. Its only transport premise is the proposed inversion relation for
the same actual quarter input and its actual inverse. -/
-- Review role: MAIN | CompactCubicTransport.no_actual_sectionTransport_inverter
theorem no_actual_sectionTransport_inverter
    (J : GlobalReturnSuccessor.sectionSpan true ≃ₗ[ℂ]
      GlobalReturnSuccessor.sectionSpan true)
    (h : ∀ f, J (GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) f) =
      GlobalReturnSuccessor.sectionTransport true
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose (J f)) :
    False := by
  let L := actualCarrierEquiv.trans (J.trans actualCarrierEquiv.symm)
  have he (f : sectionSpace) : actualCarrierEquiv (L f) = J (actualCarrierEquiv f) := by
    simp [L]
  have hl (f : sectionSpace) : L (quarterInput f) = quarterInput.symm (L f) := by
    apply actualCarrierEquiv.injective
    rw [he, quarterInput_eq_sectionTransport,
      quarterInput_inverse_eq_sectionTransport, he]
    exact h (actualCarrierEquiv f)
  apply no_inverting_conjugator L
  apply LinearMap.ext
  intro f
  simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using hl (L.symm f)

end Drk.FPL.CompactCubicTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
