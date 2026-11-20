import Drk.Papers.NoFreeParameters.MatrixBallAnchorSymmetry

/-!
At the rank-one matrix-ball anchor E11, a native pair generator commuting with
the explicit sign-change symmetry cannot have both trace zero and nonzero
response. This obstruction is on the generator itself: it does not require
the reproductive event to equal Q rather than an exponential or Cayley return.

The carrier matrix represents the same native action AX-XB on ALL four matrix
entries. Commutation forces the second displacement's off-diagonal entries to
vanish. The remaining action has weights (2k,k,k,0), k=star(v00)-v00; hence
trace zero forces k=0 and annihilates the entire generator.

For ANY real diagonal anchor diag(s,t), including the full-rank anchor I,
the same symmetry and trace constraints annihilate E12. Consequently the
native generator cannot have a nonzero scalar square. No singular-value
decomposition or coverage of arbitrary anchors is claimed by this extension.

Generator covariance and trace zero remain explicit hypotheses. The module
does not infer either from bare kernel preservation or limit uniqueness.
-/

noncomputable section
namespace Drk.FPL.MatrixBallAnchorTrace

open Matrix MatrixBallPairReturnAudit MatrixBallAnchorSymmetry
open scoped Kronecker

/-- Matrix of the native pair action on the complete four-coordinate carrier. -/
-- Review role: SUPPORT | MatrixBallAnchorTrace.nativeMatrix
def nativeMatrix (v : Tangent) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (u * v.conjTranspose - v * u.conjTranspose) ⊗ₖ (1 : Tangent) -
    (1 : Tangent) ⊗ₖ (u.conjTranspose * v - v.conjTranspose * u).transpose

-- Review role: BRIDGE | MatrixBallAnchorTrace.nativeMatrix_action
theorem nativeMatrix_action (v Z : Tangent) :
    (nativeMatrix v).mulVec (flatten Z) = flatten (pairAction u v Z) := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [nativeMatrix, flatten, pairAction, u, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.mul_apply, Matrix.vecMul,
      Matrix.one_apply, Matrix.transpose_apply] <;> ring

/-- The trace is calculated from the same action, not a separate phase field. -/
-- Review role: MAIN | MatrixBallAnchorTrace.nativeMatrix_trace
theorem nativeMatrix_trace (v : Tangent) :
    (nativeMatrix v).trace = 4 * (star (v 0 0) - v 0 0) := by
  rw [nativeMatrix, Matrix.trace_sub, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_transpose]
  simp [u, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Commutation already eliminates both off-diagonal entries of v. -/
-- Review role: BRIDGE | MatrixBallAnchorTrace.offdiagonal_zero_of_commutes
theorem offdiagonal_zero_of_commutes (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z)) :
    v 0 1 = 0 ∧ v 1 0 = 0 := by
  have h := pairAction_e22_zero_of_commutes v hcov
  rw [pairAction_e22] at h
  have h10 := congrArg (fun M : Tangent => M 1 0) h
  have h01 := congrArg (fun M : Tangent => M 0 1) h
  constructor
  · simpa using h10
  · simpa using h01

/-- The full action after covariance has only one remaining scalar k. -/
-- Review role: MAIN | MatrixBallAnchorTrace.pairAction_formula_of_commutes
theorem pairAction_formula_of_commutes (v Z : Tangent)
    (hcov : ∀ X, pairAction u v (symmetry X) = symmetry (pairAction u v X)) :
    pairAction u v Z =
      !![2 * (star (v 0 0) - v 0 0) * Z 0 0,
         (star (v 0 0) - v 0 0) * Z 0 1;
         (star (v 0 0) - v 0 0) * Z 1 0, 0] := by
  obtain ⟨h01, h10⟩ := offdiagonal_zero_of_commutes v hcov
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairAction, u, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, h01, h10] <;> ring

/-- A covariant traceless native pair generator is identically zero. -/
-- Review role: MAIN | MatrixBallAnchorTrace.pairAction_zero_of_commutes_trace
theorem pairAction_zero_of_commutes_trace (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z))
    (htrace : (nativeMatrix v).trace = 0) (Z : Tangent) :
    pairAction u v Z = 0 := by
  rw [nativeMatrix_trace] at htrace
  have hk : star (v 0 0) - v 0 0 = 0 :=
    (mul_eq_zero.mp htrace).resolve_left (by norm_num)
  rw [pairAction_formula_of_commutes v Z hcov, hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The contradiction consumes only covariance, trace, and a nonzero response
of the SAME native generator. No finite-event return formula is used. -/
-- Review role: MAIN | MatrixBallAnchorTrace.no_covariant_traceless_nonzero_pair
theorem no_covariant_traceless_nonzero_pair (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z))
    (htrace : (nativeMatrix v).trace = 0) :
    ¬ ∃ Z, pairAction u v Z ≠ 0 := by
  rintro ⟨Z, hZ⟩
  exact hZ (pairAction_zero_of_commutes_trace v hcov htrace Z)

/-- The same full-carrier matrix with both native displacements unrestricted. -/
-- Review role: SUPPORT | MatrixBallAnchorTrace.pairMatrix
def pairMatrix (U V : Tangent) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (U * V.conjTranspose - V * U.conjTranspose) ⊗ₖ (1 : Tangent) -
    (1 : Tangent) ⊗ₖ (U.conjTranspose * V - V.conjTranspose * U).transpose

private theorem blocks_action (A B Z : Tangent) :
    ((A ⊗ₖ (1 : Tangent) - (1 : Tangent) ⊗ₖ B.transpose).mulVec (flatten Z)) =
      flatten (A * Z - Z * B) := by
  rw [Matrix.sub_mulVec]
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [flatten, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] <;> ring

-- Review role: BRIDGE | MatrixBallAnchorTrace.pairMatrix_action
theorem pairMatrix_action (U V Z : Tangent) :
    (pairMatrix U V).mulVec (flatten Z) = flatten (pairAction U V Z) :=
  blocks_action _ _ _

-- Review role: SUPPORT | MatrixBallAnchorTrace.diagonalAnchor
def diagonalAnchor (s t : ℝ) : Tangent := !![(s : ℂ), 0; 0, (t : ℂ)]

-- Review role: SUPPORT | MatrixBallAnchorTrace.e12
def e12 : Tangent := !![0, 1; 0, 0]

/-- This input symmetry fixes every real diagonal anchor, including I. -/
-- Review role: BRIDGE | MatrixBallAnchorTrace.diagonalAnchor_fixed
theorem diagonalAnchor_fixed (s t : ℝ) : symmetry (diagonalAnchor s t) = diagonalAnchor s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetry, diagonalAnchor]

/-- The complete native tangent trace is four times the sole E12 coefficient. -/
-- Review role: MAIN | MatrixBallAnchorTrace.diagonalMatrix_trace
theorem diagonalMatrix_trace (s t : ℝ) (v : Tangent) :
    (pairMatrix (diagonalAnchor s t) v).trace =
      4 * ((s : ℂ) * (star (v 0 0) - v 0 0) + (t : ℂ) * (star (v 1 1) - v 1 1)) := by
  rw [pairMatrix, Matrix.trace_sub, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_transpose]
  simp [diagonalAnchor, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  ring

-- Review role: MAIN | MatrixBallAnchorTrace.diagonal_pair_e12
theorem diagonal_pair_e12 (s t : ℝ) (v : Tangent) :
    pairAction (diagonalAnchor s t) v e12 =
      !![(s : ℂ) * star (v 0 1) - (t : ℂ) * v 1 0,
         (s : ℂ) * (star (v 0 0) - v 0 0) + (t : ℂ) * (star (v 1 1) - v 1 1);
         0, (t : ℂ) * star (v 0 1) - (s : ℂ) * v 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairAction, diagonalAnchor, e12, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] <;> ring

private theorem symmetry_e12 : symmetry e12 = -e12 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [symmetry, e12]

/-- For any real diagonal anchor, covariance kills the diagonal components of
Q(E12), and trace balance kills its remaining off-diagonal component. -/
-- Review role: MAIN | MatrixBallAnchorTrace.diagonal_pair_e12_zero_of_commutes_trace
theorem diagonal_pair_e12_zero_of_commutes_trace (s t : ℝ) (v : Tangent)
    (hcov : ∀ Z, pairAction (diagonalAnchor s t) v (symmetry Z) =
      symmetry (pairAction (diagonalAnchor s t) v Z))
    (htrace : (pairMatrix (diagonalAnchor s t) v).trace = 0) :
    pairAction (diagonalAnchor s t) v e12 = 0 := by
  rw [diagonalMatrix_trace] at htrace
  have hk : (s : ℂ) * (star (v 0 0) - v 0 0) +
      (t : ℂ) * (star (v 1 1) - v 1 1) = 0 :=
    (mul_eq_zero.mp htrace).resolve_left (by norm_num)
  have h := hcov e12
  rw [symmetry_e12] at h
  have hneg : pairAction (diagonalAnchor s t) v (-e12) =
      -pairAction (diagonalAnchor s t) v e12 := by
    simp only [pairAction, Matrix.mul_neg, Matrix.neg_mul]
    abel
  rw [hneg, diagonal_pair_e12, hk] at h
  have h00 := congrArg (fun M : Tangent => M 0 0) h
  have h11 := congrArg (fun M : Tangent => M 1 1) h
  simp [symmetry] at h00 h11
  rw [diagonal_pair_e12, hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -(1 / 2 : ℂ) * h00
  · linear_combination -(1 / 2 : ℂ) * h11

/-- A nonzero scalar quadratic is incompatible with the same symmetry and
trace constraints at every real diagonal anchor, including full-rank I. -/
-- Review role: MAIN | MatrixBallAnchorTrace.no_diagonal_nonzero_quadratic
theorem no_diagonal_nonzero_quadratic (s t : ℝ) (v : Tangent)
    (hcov : ∀ Z, pairAction (diagonalAnchor s t) v (symmetry Z) =
      symmetry (pairAction (diagonalAnchor s t) v Z))
    (htrace : (pairMatrix (diagonalAnchor s t) v).trace = 0)
    (κ : ℂ) (hκ : κ ≠ 0) :
    ¬ ∀ Z, pairAction (diagonalAnchor s t) v (pairAction (diagonalAnchor s t) v Z) = κ • Z := by
  intro hquad
  have h := hquad e12
  rw [diagonal_pair_e12_zero_of_commutes_trace s t v hcov htrace] at h
  have hentry := congrArg (fun M : Tangent => M 0 1) h
  have hzero : κ = 0 := by simpa [pairAction, e12] using hentry.symm
  exact hκ hzero

end Drk.FPL.MatrixBallAnchorTrace


open Drk.FPL Drk.FPL.MatrixBallPairReturnAudit Drk.FPL.MatrixBallAnchorSymmetry
open Drk.FPL.MatrixBallAnchorTrace

example (v Z : Tangent)
    (hcov : ∀ X, pairAction u v (symmetry X) = symmetry (pairAction u v X))
    (htrace : (nativeMatrix v).trace = 0) (hZ : pairAction u v Z ≠ 0) : False :=
  no_covariant_traceless_nonzero_pair v hcov htrace ⟨Z, hZ⟩

#print axioms nativeMatrix_action
#print axioms nativeMatrix_trace
#print axioms offdiagonal_zero_of_commutes
#print axioms pairAction_formula_of_commutes
#print axioms pairAction_zero_of_commutes_trace
#print axioms no_covariant_traceless_nonzero_pair
#print axioms pairMatrix_action
#print axioms diagonalAnchor_fixed
#print axioms diagonalMatrix_trace
#print axioms diagonal_pair_e12
#print axioms diagonal_pair_e12_zero_of_commutes_trace
#print axioms no_diagonal_nonzero_quadratic