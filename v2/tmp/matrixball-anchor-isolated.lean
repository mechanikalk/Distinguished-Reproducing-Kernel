import Drk.Papers.NoFreeParameters.MatrixBallPairReturnAudit
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
A native matrix-ball pair return cannot both reproduce the determinant kernel
and commute with one symmetry fixing the rank-one anchor E11.

The symmetry is Z ↦ diag(1,-1) Z diag(1,-1). It fixes the anchor, every axial
kernel section, and the scalar phase under the determinant character of its
four-dimensional tangent action. It preserves BOTH determinant kernels.
For every second displacement v, the native pair action sends E22 into the
off-diagonal subspace, on which this symmetry is minus the identity. If the
pair action commutes with the symmetry, its value at E22 is therefore zero,
contradicting exact kernel return at E22/2.

This is a conditional exclusion for the native pair event, not the flattened
CHn vector-pair formula. The remaining construction obligation is to show that
the full input has precisely this symmetry and that its evaluated generator
inherits it. Packet fixedness or uniqueness of an unspecified limit alone
does not supply generator covariance. The native example in
MatrixBallPairReturnAudit preserves both kernels but fails this covariance.
-/

noncomputable section
namespace Drk.FPL.MatrixBallAnchorSymmetry

open Matrix MatrixBallPairReturnAudit
open scoped Kronecker ComplexOrder

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.D
def D : Tangent := !![1, 0; 0, -1]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.symmetry
def symmetry (Z : Tangent) : Tangent := !![Z 0 0, -Z 0 1; -Z 1 0, Z 1 1]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.e22
def e22 : Tangent := !![0, 0; 0, 1]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.probe
def probe : Tangent := (1 / 2 : ℂ) • e22

/-- The sign change is an actual left-right unitary matrix-chart symmetry. -/
-- Review role: BRIDGE | MatrixBallAnchorSymmetry.symmetry_eq_conjugation
theorem symmetry_eq_conjugation (Z : Tangent) : symmetry Z = D * Z * D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetry, D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.symmetry_involutive
theorem symmetry_involutive (Z : Tangent) : symmetry (symmetry Z) = Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetry]

-- Review role: BRIDGE | MatrixBallAnchorSymmetry.symmetry_anchor_fixed
theorem symmetry_anchor_fixed : symmetry u = u := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [symmetry, u]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.symmetry_e22_fixed
theorem symmetry_e22_fixed : symmetry e22 = e22 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [symmetry, e22]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.symmetry_smul
theorem symmetry_smul (c : ℂ) (Z : Tangent) : symmetry (c • Z) = c • symmetry Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetry]

private theorem symmetry_gram (Z W : Tangent) :
    symmetry Z * (symmetry W).conjTranspose = symmetry (Z * W.conjTranspose) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetry, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem symmetry_determinants (M : Tangent) :
    (1 + symmetry M).det = (1 + M).det ∧
      (1 - symmetry M).det = (1 - M).det := by
  constructor <;> simp [Matrix.det_fin_two, symmetry]

/-- Both native determinant kernels preserve this same nontrivial symmetry. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.kernel_symmetry
theorem kernel_symmetry (compact : Bool) (Z W : Tangent) :
    kernel compact (symmetry Z) (symmetry W) = kernel compact Z W := by
  rw [kernel, symmetry_gram]
  cases compact <;> simp only [kernel, Bool.false_eq_true, ↓reduceIte,
    (symmetry_determinants (Z * W.conjTranspose)).1,
    (symmetry_determinants (Z * W.conjTranspose)).2]

/-- Every indexed axial marker is fixed individually by pullback. -/
-- Review role: BRIDGE | MatrixBallAnchorSymmetry.axial_section_fixed
theorem axial_section_fixed (compact : Bool) (c : ℂ) (Z : Tangent) :
    kernel compact (symmetry Z) (c • u) = kernel compact Z (c • u) := by
  have h := kernel_symmetry compact Z (c • u)
  simpa only [symmetry_smul, symmetry_anchor_fixed] using h

/-- The complete four-coordinate tangent action, retaining both off-diagonals. -/
-- Review role: SUPPORT | MatrixBallAnchorSymmetry.symmetryMatrix
def symmetryMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := D ⊗ₖ D

-- Review role: BRIDGE | MatrixBallAnchorSymmetry.symmetryMatrix_action
theorem symmetryMatrix_action (Z : Tangent) :
    symmetryMatrix.mulVec (flatten Z) = flatten (symmetry Z) := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [symmetryMatrix, D, flatten, symmetry, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A phase transported by the tangent determinant is fixed by this symmetry. -/
-- Review role: BRIDGE | MatrixBallAnchorSymmetry.symmetryMatrix_det
theorem symmetryMatrix_det : symmetryMatrix.det = 1 := by
  rw [symmetryMatrix, Matrix.det_kronecker]
  norm_num [D, Matrix.det_fin_two]

-- Review role: SUPPORT | MatrixBallAnchorSymmetry.determinant_phase_fixed
theorem determinant_phase_fixed (δ : ℂ) : symmetryMatrix.det * δ = δ := by
  rw [symmetryMatrix_det, one_mul]

private theorem symmetry_mul (X Y : Tangent) : symmetry (X * Y) = symmetry X * symmetry Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetry, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem symmetry_sub (X Y : Tangent) : symmetry (X - Y) = symmetry X - symmetry Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetry] <;> ring

private theorem symmetry_adjoint (X : Tangent) :
    symmetry X.conjTranspose = (symmetry X).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetry]

/-- Native pair naturality transports BOTH defining displacements. It does
not identify the second displacement of a fixed one-anchor input. -/
-- Review role: BRIDGE | MatrixBallAnchorSymmetry.pairAction_covariant
theorem pairAction_covariant (U V Z : Tangent) :
    pairAction (symmetry U) (symmetry V) (symmetry Z) = symmetry (pairAction U V Z) := by
  simp only [pairAction, symmetry_sub, symmetry_mul, symmetry_adjoint]

-- Review role: BRIDGE | MatrixBallAnchorSymmetry.pairAction_commutes_of_second_fixed
theorem pairAction_commutes_of_second_fixed (v : Tangent) (hv : symmetry v = v)
    (Z : Tangent) :
    pairAction u v (symmetry Z) = symmetry (pairAction u v Z) := by
  simpa only [symmetry_anchor_fixed, hv] using pairAction_covariant u v Z

/-- The SAME native pair formula is tested, with completely arbitrary v. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.pairAction_e22
theorem pairAction_e22 (v : Tangent) :
    pairAction u v e22 = !![0, star (v 1 0); star (v 0 1), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairAction, u, e22, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

-- Review role: BRIDGE | MatrixBallAnchorSymmetry.symmetry_pairAction_e22
theorem symmetry_pairAction_e22 (v : Tangent) :
    symmetry (pairAction u v e22) = -(pairAction u v e22) := by
  rw [pairAction_e22]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetry]

/-- Generator covariance at a single fixed probe already forces its response
to vanish. No separate invariance of the second displacement is needed. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.pairAction_e22_zero_of_commutes
theorem pairAction_e22_zero_of_commutes (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z)) :
    pairAction u v e22 = 0 := by
  have h := hcov e22
  rw [symmetry_e22_fixed, symmetry_pairAction_e22] at h
  ext i j
  have hij := congrArg (fun M : Tangent => M i j) h
  simp only [Matrix.neg_apply] at hij
  have hz : (2 : ℂ) * pairAction u v e22 i j = 0 := by linear_combination hij
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem pairAction_smul (v X : Tangent) (c : ℂ) :
    pairAction u v (c • X) = c • pairAction u v X := by
  simp [pairAction, smul_sub]

-- Review role: BRIDGE | MatrixBallAnchorSymmetry.pairAction_probe_zero_of_commutes
theorem pairAction_probe_zero_of_commutes (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z)) :
    pairAction u v probe = 0 := by
  rw [probe, pairAction_smul, pairAction_e22_zero_of_commutes v hcov, smul_zero]

/-- The witness lies strictly inside the matrix-ball chart; these are its
exact algebraic kernel values on the two dual faces. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.probe_kernel_values
theorem probe_kernel_values :
    kernel true probe probe = (625 / 256 : ℂ) ∧
      kernel false probe probe = (256 / 81 : ℂ) := by
  constructor <;> norm_num [kernel, probe, e22, Matrix.det_fin_two,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]

-- Review role: BRIDGE | MatrixBallAnchorSymmetry.probe_defect_diagonal
theorem probe_defect_diagonal :
    (1 : Tangent) - probe.conjTranspose * probe = diagonal ![1, (3 / 4 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [probe, e22, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, map_ofNat]

/-- The finite contradiction probe is strictly inside the noncompact domain. -/
-- Review role: BRIDGE | MatrixBallAnchorSymmetry.probe_interior
theorem probe_interior : ((1 : Tangent) - probe.conjTranspose * probe).PosDef := by
  rw [probe_defect_diagonal]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

/-- Every native pair at E11 fails exact compact return if its generator
commutes with the displayed anchor-fixing symmetry. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.no_compact_return_of_commutes
theorem no_compact_return_of_commutes (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z)) :
    ¬ (∀ Z W, kernel true (pairAction u v Z) (pairAction u v W) = kernel true Z W) := by
  intro hreturn
  have h := hreturn probe probe
  rw [pairAction_probe_zero_of_commutes v hcov, probe_kernel_values.1] at h
  norm_num [kernel] at h

/-- The SAME obstruction already prevents exact return on the noncompact face. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.no_noncompact_return_of_commutes
theorem no_noncompact_return_of_commutes (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z)) :
    ¬ (∀ Z W, kernel false (pairAction u v Z) (pairAction u v W) = kernel false Z W) := by
  intro hreturn
  have h := hreturn probe probe
  rw [pairAction_probe_zero_of_commutes v hcov, probe_kernel_values.2] at h
  norm_num [kernel] at h

/-- Only interior return is needed; no identity outside the matrix ball is
assumed to reach the contradiction. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.no_interior_return_of_commutes
theorem no_interior_return_of_commutes (compact : Bool) (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z)) :
    ¬ (∀ Z W, ((1 : Tangent) - Z.conjTranspose * Z).PosDef →
      ((1 : Tangent) - W.conjTranspose * W).PosDef →
      kernel compact (pairAction u v Z) (pairAction u v W) = kernel compact Z W) := by
  intro hreturn
  have h := hreturn probe probe probe_interior probe_interior
  rw [pairAction_probe_zero_of_commutes v hcov] at h
  cases compact
  · rw [probe_kernel_values.2] at h
    norm_num [kernel] at h
  · rw [probe_kernel_values.1] at h
    norm_num [kernel] at h

/-- No selector from only the entering anchor and the determinant phase can
both respect the displayed input symmetry and produce a native pair event
returning either kernel. Naturality is explicit here; the theorem does not
deduce it from determinism or bare limit uniqueness. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.no_equivariant_pair_selection
theorem no_equivariant_pair_selection (compact : Bool) (select : Tangent → ℂ → Tangent)
    (hnatural : ∀ U δ, select (symmetry U) δ = symmetry (select U δ)) (δ : ℂ) :
    ¬ (∀ Z W, ((1 : Tangent) - Z.conjTranspose * Z).PosDef →
      ((1 : Tangent) - W.conjTranspose * W).PosDef →
      kernel compact (pairAction u (select u δ) Z) (pairAction u (select u δ) W) =
        kernel compact Z W) := by
  have hfixed : symmetry (select u δ) = select u δ := by
    simpa only [symmetry_anchor_fixed] using (hnatural u δ).symm
  exact no_interior_return_of_commutes compact (select u δ)
    (pairAction_commutes_of_second_fixed _ hfixed)

/-- The exact-return example survives by failing this particular full-input
covariance condition; there is no conflict between the two calculations. -/
-- Review role: MAIN | MatrixBallAnchorSymmetry.known_pair_not_commuting
theorem known_pair_not_commuting :
    ¬ (∀ Z, pairAction u MatrixBallPairReturnAudit.v (symmetry Z) =
      symmetry (pairAction u MatrixBallPairReturnAudit.v Z)) := by
  intro hcov
  exact no_compact_return_of_commutes _ hcov (exact_kernel_return true)

end Drk.FPL.MatrixBallAnchorSymmetry


open Drk.FPL Drk.FPL.MatrixBallPairReturnAudit Drk.FPL.MatrixBallAnchorSymmetry

example (v : Tangent)
    (hcov : ∀ Z, pairAction u v (symmetry Z) = symmetry (pairAction u v Z))
    (hreturn : ∀ Z W, kernel true (pairAction u v Z) (pairAction u v W) = kernel true Z W) :
    False := no_compact_return_of_commutes v hcov hreturn

#print axioms symmetry_eq_conjugation
#print axioms symmetry_involutive
#print axioms symmetry_anchor_fixed
#print axioms symmetry_e22_fixed
#print axioms symmetry_smul
#print axioms kernel_symmetry
#print axioms axial_section_fixed
#print axioms symmetryMatrix_action
#print axioms symmetryMatrix_det
#print axioms determinant_phase_fixed
#print axioms pairAction_covariant
#print axioms pairAction_commutes_of_second_fixed
#print axioms pairAction_e22
#print axioms symmetry_pairAction_e22
#print axioms pairAction_e22_zero_of_commutes
#print axioms pairAction_probe_zero_of_commutes
#print axioms probe_kernel_values
#print axioms probe_defect_diagonal
#print axioms probe_interior
#print axioms no_compact_return_of_commutes
#print axioms no_noncompact_return_of_commutes
#print axioms no_interior_return_of_commutes
#print axioms no_equivariant_pair_selection
#print axioms known_pair_not_commuting