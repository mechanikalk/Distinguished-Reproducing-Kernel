import Drk.Papers.NoFreeParameters.BackwardReturnSelection

/-!
The determinant chart kernel on the complex 2 by 2 matrix ball detects the
Hilbert--Schmidt pairing in its first jet. Consequently the existing CHn
vector-pair return, when applied to the four flattened matrix entries, cannot
give a nontrivial exact two-term return of this kernel.

The return tested here is explicitly the flattened vector-pair formula from
CommutatorSelection. It is not the native Grassmannian double commutator
X ↦ (UVᴴ − VUᴴ)X − X(UᴴV − VᴴU). The latter has a different image bound;
this module does not exclude that native matrix-ball construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.MatrixBallVectorPairObstruction

open Matrix Filter Topology
open KernelJetCarrier BackwardReturnSelection
open scoped Matrix.Norms.Elementwise

abbrev Index := Fin 2 × Fin 2
abbrev Coordinate := Index → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def unflatten (z : Coordinate) : Mat := fun i j => z (i, j)

/-- The compact determinant kernel, with the matrix-ball exponent four. -/
def compactKernel (z w : Coordinate) : ℂ :=
  ((1 : Mat) + unflatten z * (unflatten w).conjTranspose).det ^ 4

private theorem trace_overlap (z w : Coordinate) :
    (unflatten z * (unflatten w).conjTranspose).trace = overlap z w := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, unflatten, overlap,
    Fintype.sum_prod_type]

private theorem unflatten_real_smul (t : ℝ) (w : Coordinate) :
    unflatten (t • w) = (t : ℂ) • unflatten w := by
  ext i j
  simp [unflatten, Complex.real_smul]

/-- Differentiating the determinant kernel itself supplies the ordinary
Hilbert--Schmidt pairing. No scalar-overlap kernel formula is substituted. -/
-- Review role: BRIDGE | MatrixBallVectorPairObstruction.compact_first_derivative
theorem compact_first_derivative (z w : Coordinate) :
    HasDerivAt (fun t : ℝ => compactKernel z (t • w)) (4 * overlap z w) 0 := by
  let M : Mat := unflatten z * (unflatten w).conjTranspose
  have hM : HasDerivAt (fun t : ℝ => (1 : Mat) + (t : ℂ) • M) M 0 := by
    simpa only [zero_add, Complex.ofReal_one, one_smul, id_eq, Pi.add_apply] using
      (hasDerivAt_const (0 : ℝ) (1 : Mat)).add
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const M)
  have hd := TraceReturn.determinant_hasDerivAt
    (fun t : ℝ => (1 : Mat) + (t : ℂ) • M) M (by simp) hM
  have hp := hd.pow 4
  have hf : (fun t : ℝ => compactKernel z (t • w)) =
      (fun t : ℝ => ((1 : Mat) + (t : ℂ) • M).det ^ 4) := by
    funext t
    simp [compactKernel, unflatten_real_smul, M, Matrix.conjTranspose_smul]
  rw [hf]
  simpa [M, trace_overlap] using hp

/-- The exact determinant kernel return determines the flat Hermitian metric. -/
-- Review role: BRIDGE | MatrixBallVectorPairObstruction.overlap_of_kernel_return
theorem overlap_of_kernel_return (R : Matrix Index Index ℂ)
    (hreturn : ∀ z w, compactKernel (R.mulVec z) (R.mulVec w) = compactKernel z w)
    (z w : Coordinate) : overlap (R.mulVec z) (R.mulVec w) = overlap z w := by
  have he : (fun t : ℝ => compactKernel (R.mulVec z) (t • R.mulVec w)) =
      (fun t : ℝ => compactKernel z (t • w)) := by
    funext t
    simpa only [Matrix.mulVec_smul] using hreturn z (t • w)
  have h₁ := compact_first_derivative (R.mulVec z) (R.mulVec w)
  rw [he] at h₁
  have h := h₁.unique (compact_first_derivative z w)
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

/-- Exact determinant-kernel reproduction forces the whole four-coordinate
transport to be unitary. This is a necessary condition, not a converse. -/
-- Review role: BRIDGE | MatrixBallVectorPairObstruction.unitary_of_kernel_return
theorem unitary_of_kernel_return (R : Matrix Index Index ℂ)
    (hreturn : ∀ z w, compactKernel (R.mulVec z) (R.mulVec w) = compactKernel z w) :
    R.conjTranspose * R = 1 := by
  apply KernelReturnRigidity.unitary_of_kernel_return true 1 (by decide) R
  intro z w
  simp only [kernel, ↓reduceIte,
    overlap_of_kernel_return R hreturn z w]

/-- A nonzero flattened CHn pair generator cannot return the matrix-ball
determinant kernel through a real two-term event with nonzero mixed term.
This statement concerns that specified return formula, not all native
matrix-ball isometries or all possible reproductive rules. -/
-- Review role: MAIN | MatrixBallVectorPairObstruction.no_flat_pair_twoTerm_return
theorem no_flat_pair_twoTerm_return (u v : Coordinate)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0) :
    ¬ (∀ z w,
      compactKernel ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) =
          compactKernel z w) := by
  intro hreturn
  have hunit := unitary_of_kernel_return _ hreturn
  have hskew := KernelJetGenerator.tangentGenerator_skew u v
  have hquad := quadratic_of_twoTerm_unitary _ hskew hb hunit
  have hc := coefficient_ne_zero _ hskew hne hquad
  have hdim := QuadraticCommutatorSelection.dimension_le_two u v _ hc hquad
  norm_num [Index] at hdim

/-- The quarter return itself is impossible for every flattened defining pair;
exact kernel return supplies nondegeneracy, so no nonzero-generator premise is
needed for this event. -/
-- Review role: MAIN | MatrixBallVectorPairObstruction.no_flat_pair_quarter_return
theorem no_flat_pair_quarter_return (u v : Coordinate) :
    ¬ (∀ z w,
      compactKernel ((CommutatorSelection.tangentGenerator u v).mulVec z)
        ((CommutatorSelection.tangentGenerator u v).mulVec w) = compactKernel z w) := by
  intro hreturn
  have hunit := unitary_of_kernel_return _ hreturn
  have hquad := quadratic_of_twoTerm_unitary _
    (KernelJetGenerator.tangentGenerator_skew u v) (a := 0) (b := 1)
    (by norm_num) (by simpa [twoTerm] using hunit)
  have hdim := QuadraticCommutatorSelection.dimension_le_two u v (-1)
    (by norm_num) (by simpa using hquad)
  norm_num [Index] at hdim

/-- A unit matrix-entry marker; these are vectors only for the flattened
formula being audited. -/
def entryVector (i j : Fin 2) : Coordinate :=
  fun k => if k = (i, j) then 1 else 0

/-- A small transverse probe inside the matrix ball. -/
def missedProbe : Coordinate := (1 / 2 : ℂ) • entryVector 1 1

/-- For the pair E11,E21 the flattened pair generator misses E22 entirely. -/
-- Review role: SUPPORT | MatrixBallVectorPairObstruction.flat_pair_kills_probe
theorem flat_pair_kills_probe :
    (CommutatorSelection.tangentGenerator (entryVector 0 0)
      (entryVector 1 0)).mulVec missedProbe = 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [entryVector, missedProbe, CommutatorSelection.tangentGenerator,
      CommutatorSelection.pairBlock, Matrix.mulVec, dotProduct, Matrix.trace,
      Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The missing direction is detected by the determinant kernel itself. -/
-- Review role: SUPPORT | MatrixBallVectorPairObstruction.missed_probe_kernel
theorem missed_probe_kernel : compactKernel missedProbe missedProbe = 625 / 256 := by
  norm_num [compactKernel, unflatten, missedProbe, entryVector, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, map_ofNat]

/-- At the same probe the flattened quarter return changes the bare kernel
from 625/256 to 1. This is a direct interior defect, not just a rank estimate. -/
-- Review role: MAIN | MatrixBallVectorPairObstruction.flat_pair_probe_defect
theorem flat_pair_probe_defect :
    compactKernel
        ((CommutatorSelection.tangentGenerator (entryVector 0 0)
          (entryVector 1 0)).mulVec missedProbe)
        ((CommutatorSelection.tangentGenerator (entryVector 0 0)
          (entryVector 1 0)).mulVec missedProbe) = 1 ∧
      compactKernel missedProbe missedProbe = 625 / 256 ∧
      (1 : ℂ) ≠ 625 / 256 := by
  refine ⟨?_, missed_probe_kernel, by norm_num⟩
  rw [flat_pair_kills_probe]
  norm_num [compactKernel, unflatten, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]

end Drk.FPL.MatrixBallVectorPairObstruction
