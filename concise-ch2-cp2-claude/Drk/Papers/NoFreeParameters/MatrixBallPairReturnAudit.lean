import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
A native rectangular-block pair calculation on the complex 2 by 2 matrix
carrier. The displacement pair E11,E21 gives the tangent action X ↦ J X,
J = [[0,1],[-1,0]]. This action regenerates its own defining pair, returns
both determinant kernels, and has a skew-unitary, traceless, determinant-one
matrix on the full four-complex-dimensional tangent carrier.

The native block action AX-XB is not the rank-two vector-pair action on a
flattened carrier. These exact calculations verify the displayed necessary
constraints; they do not construct a full DRK action, admitted domain,
reproductive measure, or presentation limit. The reciprocal kernel is used
algebraically with Lean's totalized inverse; its return identity in particular
holds on any geometric chart where it is defined analytically.
-/

noncomputable section
namespace Drk.FPL.MatrixBallPairReturnAudit

open Matrix
open scoped Kronecker

-- Review role: SUPPORT | MatrixBallPairReturnAudit.Tangent
abbrev Tangent := Matrix (Fin 2) (Fin 2) ℂ

-- Review role: SUPPORT | MatrixBallPairReturnAudit.u
def u : Tangent := !![1, 0; 0, 0]

-- Review role: SUPPORT | MatrixBallPairReturnAudit.v
def v : Tangent := !![0, 0; 1, 0]

-- Review role: SUPPORT | MatrixBallPairReturnAudit.J
def J : Tangent := !![0, 1; -1, 0]

/-- The native stabilizer action of a rectangular tangent displacement pair. -/
-- Review role: SUPPORT | MatrixBallPairReturnAudit.pairAction
def pairAction (U V X : Tangent) : Tangent :=
  (U * V.conjTranspose - V * U.conjTranspose) * X -
    X * (U.conjTranspose * V - V.conjTranspose * U)

/-- Noncompact off-diagonal displacement in the 4 by 4 homogeneous algebra. -/
-- Review role: SUPPORT | MatrixBallPairReturnAudit.displacement
def displacement (X : Tangent) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks 0 X X.conjTranspose 0

/-- Compute both stabilizer blocks; the right block is retained. -/
-- Review role: BRIDGE | MatrixBallPairReturnAudit.displacement_commutator
theorem displacement_commutator (U V : Tangent) :
    ⁅displacement U, displacement V⁆ =
      fromBlocks (U * V.conjTranspose - V * U.conjTranspose) 0 0
        (U.conjTranspose * V - V.conjTranspose * U) := by
  ext i j
  cases i <;> cases j <;>
    simp [Ring.lie_def, displacement, Matrix.mul_apply, Fintype.sum_sum_type]

/-- The upper-right block of the double bracket is the native tangent action. -/
-- Review role: MAIN | MatrixBallPairReturnAudit.double_commutator_tangent
theorem double_commutator_tangent (U V X : Tangent) :
    (⁅⁅displacement U, displacement V⁆, displacement X⁆).toBlocks₁₂ =
      pairAction U V X := by
  rw [displacement_commutator]
  ext i j
  simp [Matrix.toBlocks₁₂, Ring.lie_def, displacement, pairAction,
    Matrix.mul_apply, Fintype.sum_sum_type]

/-- The specified pair has no right stabilizer block. -/
-- Review role: BRIDGE | MatrixBallPairReturnAudit.pair_blocks
theorem pair_blocks :
    u * v.conjTranspose - v * u.conjTranspose = J ∧
      u.conjTranspose * v - v.conjTranspose * u = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [u, v, J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The actual pair action is left multiplication on every matrix coordinate. -/
-- Review role: MAIN | MatrixBallPairReturnAudit.pairAction_eq_left
theorem pairAction_eq_left (X : Tangent) : pairAction u v X = J * X := by
  simp only [pairAction, pair_blocks.1, pair_blocks.2, Matrix.mul_zero, sub_zero]

-- Review role: SUPPORT | MatrixBallPairReturnAudit.J_square
theorem J_square : J * J = -(1 : Tangent) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]

-- Review role: SUPPORT | MatrixBallPairReturnAudit.J_skew
theorem J_skew : J.conjTranspose = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J]

-- Review role: SUPPORT | MatrixBallPairReturnAudit.J_unitary
theorem J_unitary : J.conjTranspose * J = 1 := by
  rw [J_skew, Matrix.neg_mul, J_square]
  ext i j
  simp

-- Review role: SUPPORT | MatrixBallPairReturnAudit.J_det
theorem J_det : J.det = 1 := by norm_num [J, Matrix.det_fin_two]

/-- The SAME pair-generated action has a negative square on the entire carrier. -/
-- Review role: MAIN | MatrixBallPairReturnAudit.return_square
theorem return_square (X : Tangent) : pairAction u v (pairAction u v X) = -X := by
  rw [pairAction_eq_left, pairAction_eq_left, ← Matrix.mul_assoc, J_square]
  simp

/-- Both carried displacements move, and they regenerate the same pair action. -/
-- Review role: BRIDGE | MatrixBallPairReturnAudit.return_pair
theorem return_pair : pairAction u v u = -v ∧ pairAction u v v = u := by
  simp only [pairAction_eq_left]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [u, v, J, Matrix.mul_apply, Fin.sum_univ_two]

-- Review role: MAIN | MatrixBallPairReturnAudit.pair_regeneration
theorem pair_regeneration (X : Tangent) :
    pairAction (pairAction u v u) (pairAction u v v) X = pairAction u v X := by
  rw [return_pair.1, return_pair.2]
  simp only [pairAction, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

/-- The full Hermitian matrix, not only its determinant, is preserved. This
also preserves a matrix-ball condition expressed through I-XᴴX. -/
-- Review role: MAIN | MatrixBallPairReturnAudit.gram_return
theorem gram_return (X : Tangent) :
    (pairAction u v X).conjTranspose * pairAction u v X = X.conjTranspose * X := by
  simp only [pairAction_eq_left, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J.conjTranspose J X, J_unitary,
    Matrix.one_mul]

/-- Compact and noncompact determinant representatives on the SAME matrix chart. -/
-- Review role: SUPPORT | MatrixBallPairReturnAudit.kernel
def kernel (compact : Bool) (Z W : Tangent) : ℂ :=
  if compact then (1 + Z * W.conjTranspose).det ^ 4
  else ((1 - Z * W.conjTranspose).det ^ 4)⁻¹

private theorem determinant_return (Z W : Tangent) :
    (1 + (J * Z) * (J * W).conjTranspose).det = (1 + Z * W.conjTranspose).det ∧
    (1 - (J * Z) * (J * W).conjTranspose).det = (1 - Z * W.conjTranspose).det := by
  have hprod : (J * Z) * (J * W).conjTranspose =
      J * (Z * W.conjTranspose * J.conjTranspose) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcancel : Z * W.conjTranspose * J.conjTranspose * J = Z * W.conjTranspose := by
    rw [Matrix.mul_assoc, J_unitary, Matrix.mul_one]
  constructor
  · rw [hprod, Matrix.det_one_add_mul_comm, hcancel]
  · rw [hprod, Matrix.det_one_sub_mul_comm, hcancel]

/-- The native return reproduces BOTH determinant kernels, with no scalar
renormalization and with all four tangent coordinates retained. -/
-- Review role: MAIN | MatrixBallPairReturnAudit.exact_kernel_return
theorem exact_kernel_return (compact : Bool) (Z W : Tangent) :
    kernel compact (pairAction u v Z) (pairAction u v W) = kernel compact Z W := by
  rw [pairAction_eq_left, pairAction_eq_left]
  cases compact <;> simp only [kernel, Bool.false_eq_true, ↓reduceIte,
    (determinant_return Z W).1, (determinant_return Z W).2]

/-- Row-column labels identify the complete tangent carrier with four complex
coordinates, rather than with the two-vector span of u and v. -/
-- Review role: SUPPORT | MatrixBallPairReturnAudit.flatten
def flatten (X : Tangent) : Fin 2 × Fin 2 → ℂ := fun ij => X ij.1 ij.2

-- Review role: SUPPORT | MatrixBallPairReturnAudit.carrierMatrix
def carrierMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := J ⊗ₖ (1 : Tangent)

-- Review role: BRIDGE | MatrixBallPairReturnAudit.carrierMatrix_action
theorem carrierMatrix_action (X : Tangent) :
    carrierMatrix.mulVec (flatten X) = flatten (pairAction u v X) := by
  rw [pairAction_eq_left]
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;>
    simp [carrierMatrix, flatten, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.mul_apply, Matrix.one_apply]

-- Review role: MAIN | MatrixBallPairReturnAudit.carrier_dimension
theorem carrier_dimension : Module.finrank ℂ Tangent = 4 := by
  simp [Tangent, Module.finrank_matrix]

-- Review role: MAIN | MatrixBallPairReturnAudit.carrier_square
theorem carrier_square : carrierMatrix * carrierMatrix = -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [carrierMatrix, ← Matrix.mul_kronecker_mul, J_square, Matrix.one_mul]
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [hij, hkl, Prod.mk.injEq]

-- Review role: MAIN | MatrixBallPairReturnAudit.carrier_skew
theorem carrier_skew : carrierMatrix.conjTranspose = -carrierMatrix := by
  rw [carrierMatrix, Matrix.conjTranspose_kronecker, J_skew, Matrix.conjTranspose_one]
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  simp

-- Review role: MAIN | MatrixBallPairReturnAudit.carrier_unitary
theorem carrier_unitary : carrierMatrix.conjTranspose * carrierMatrix = 1 := by
  rw [carrier_skew, Matrix.neg_mul, carrier_square]
  ext i j
  simp

-- Review role: MAIN | MatrixBallPairReturnAudit.carrier_trace
theorem carrier_trace : carrierMatrix.trace = 0 := by
  rw [carrierMatrix, Matrix.trace_kronecker]
  norm_num [J, Matrix.trace, Fin.sum_univ_two]

-- Review role: MAIN | MatrixBallPairReturnAudit.carrier_det
theorem carrier_det : carrierMatrix.det = 1 := by
  rw [carrierMatrix, Matrix.det_kronecker, J_det]
  simp

end Drk.FPL.MatrixBallPairReturnAudit
