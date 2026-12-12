import Drk.Papers.NoFreeParameters.KernelReturnRigidity
import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection
import Mathlib.Analysis.Matrix.PosDef

/-!
A positive finite number of evaluations cannot repair a kernel defect when
those evaluations repeatedly apply the same full intrinsic commutator Q.
The endpoint kernel equation alone forces Q to be unitary, hence Q² = -I,
and the established single-pair theorem selects complex dimension two.

This proves an obstruction for every positive power of that calculated return.
It does not identify an arbitrary DRK action or its recursive return block
with this matrix power. Neither one-step kernel return nor a quadratic is
assumed in the finite-return results below. Both signed kernels are retained.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.FiniteReturnSelection

open Matrix KernelJetCarrier CommutatorSelection Filter Topology
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem positive_pow_eq_one (B : Matrix n n ℂ) (hB : B.PosSemidef)
    (r : ℕ) (hr : 0 < r) (hpow : B ^ r = 1) : B = 1 := by
  let E := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hB.isHermitian.eigenvectorUnitary)
  have hdiag : E B = diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) :=
    hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hd : (diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) : Matrix n n ℂ) ^ r = 1 := by
    rw [← hdiag, ← map_pow, hpow, map_one]
  have he : ∀ i, hB.isHermitian.eigenvalues i = 1 := by
    intro i
    have hi := congrArg (fun M : Matrix n n ℂ => M i i) hd
    simp only [diagonal_pow, diagonal_apply_eq, Pi.pow_apply, Function.comp_apply,
      Matrix.one_apply_eq] at hi
    have hiC : (hB.isHermitian.eigenvalues i : ℂ) ^ r = 1 := hi
    have hp : hB.isHermitian.eigenvalues i ^ r = 1 := by exact_mod_cast hiC
    exact (pow_eq_one_iff_of_nonneg (hB.eigenvalues_nonneg i) (by omega)).mp hp
  apply E.injective
  change E B = E 1
  rw [hdiag, map_one]
  ext i j
  simp [he, diagonal, Matrix.one_apply]

/-- If a positive power of a skew-Hermitian matrix is unitary, then the
matrix itself is unitary. Positivity of Q†Q rules out delayed cancellation. -/
-- Review role: BRIDGE | FiniteReturnSelection.unitary_of_unitary_power
theorem unitary_of_unitary_power (Q : Matrix n n ℂ)
    (hskew : Q.conjTranspose = -Q) (r : ℕ) (hr : 0 < r)
    (hpower : (Q ^ r).conjTranspose * Q ^ r = 1) :
    Q.conjTranspose * Q = 1 := by
  have hcomm : Commute Q.conjTranspose Q := by
    show Q.conjTranspose * Q = Q * Q.conjTranspose
    rw [hskew, neg_mul, mul_neg]
  apply positive_pow_eq_one _ (posSemidef_conjTranspose_mul_self Q) r hr
  rw [hcomm.mul_pow]
  simpa only [Matrix.conjTranspose_pow] using hpower

/-- Exact canonical kernel return after any positive number of applications
of the same skew generator implies one-step unitarity. The intermediate
kernel evaluations are not assumed exact. -/
-- Review role: BRIDGE | FiniteReturnSelection.unitary_of_finite_kernel_return
theorem unitary_of_finite_kernel_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (Q : Matrix n n ℂ) (hskew : Q.conjTranspose = -Q)
    (r : ℕ) (hr : 0 < r)
    (hreturn : ∀ z w, kernel compact p ((Q ^ r).mulVec z) ((Q ^ r).mulVec w) =
      kernel compact p z w) : Q.conjTranspose * Q = 1 :=
  unitary_of_unitary_power Q hskew r hr
    (KernelReturnRigidity.unitary_of_kernel_return compact p hp (Q ^ r) hreturn)

/-- The intrinsic scalar quadratic follows from finite endpoint return alone.
No one-step return, trace balance, determinant equation or quadratic is input. -/
-- Review role: MAIN | FiniteReturnSelection.quadratic_of_finite_kernel_return
theorem quadratic_of_finite_kernel_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (u v : n → ℂ) (r : ℕ) (hr : 0 < r)
    (hreturn : ∀ z w,
      kernel compact p (((tangentGenerator u v) ^ r).mulVec z)
        (((tangentGenerator u v) ^ r).mulVec w) = kernel compact p z w) :
    tangentGenerator u v * tangentGenerator u v = -1 := by
  have hunit := unitary_of_finite_kernel_return compact p hp (tangentGenerator u v)
    (KernelJetGenerator.tangentGenerator_skew u v) r hr hreturn
  calc
    _ = -((tangentGenerator u v).conjTranspose * tangentGenerator u v) := by
      rw [KernelJetGenerator.tangentGenerator_skew, neg_mul, neg_neg]
    _ = -1 := by rw [hunit]

/-- In complex dimension at least two, finite kernel return through repeated
applications of the full single-pair commutator selects dimension two. -/
-- Review role: MAIN | FiniteReturnSelection.dimension_two_of_finite_kernel_return
theorem dimension_two_of_finite_kernel_return (compact : Bool) {m : ℕ}
    (u v : Fin (m + 2) → ℂ) (r : ℕ) (hr : 0 < r)
    (hreturn : ∀ z w,
      kernel compact (m + 3) (((tangentGenerator u v) ^ r).mulVec z)
        (((tangentGenerator u v) ^ r).mulVec w) = kernel compact (m + 3) z w) :
    m + 2 = 2 := by
  apply QuadraticCommutatorSelection.dimension_two u v (-1) (by norm_num)
  simpa using quadratic_of_finite_kernel_return compact (m + 3) (by omega) u v r hr hreturn

/-- In higher dimension every positive power of every such intrinsic return
has a kernel defect arbitrarily close to the chart origin. Extra evaluations
cannot remove that defect. This concerns the specified return family. -/
-- Review role: MAIN | FiniteReturnSelection.higher_dimension_finite_local_defect
theorem higher_dimension_finite_local_defect (compact : Bool) {m : ℕ}
    (hm : 2 < m + 2) (u v : Fin (m + 2) → ℂ) (r : ℕ) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z w, ‖z‖ < ε ∧ ‖w‖ < ε ∧
      kernel compact (m + 3) (((tangentGenerator u v) ^ r).mulVec z)
        (((tangentGenerator u v) ^ r).mulVec w) ≠ kernel compact (m + 3) z w := by
  by_contra h
  push Not at h
  have hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3) (((tangentGenerator u v) ^ r).mulVec z)
        (((tangentGenerator u v) ^ r).mulVec w) = kernel compact (m + 3) z w := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (m + 2) → ℂ) hε] with z hz
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (m + 2) → ℂ) hε] with w hw
    exact h z w (by simpa using hz) (by simpa using hw)
  have hunit := unitary_of_unitary_power (tangentGenerator u v)
    (KernelJetGenerator.tangentGenerator_skew u v) r hr
    (KernelReturnRigidity.unitary_of_local_kernel_return compact (m + 3) (by omega)
      ((tangentGenerator u v) ^ r) hreturn)
  have hquad : tangentGenerator u v * tangentGenerator u v = -1 := by
    calc
      _ = -((tangentGenerator u v).conjTranspose * tangentGenerator u v) := by
        rw [KernelJetGenerator.tangentGenerator_skew, neg_mul, neg_neg]
      _ = -1 := by rw [hunit]
  have hdim := QuadraticCommutatorSelection.dimension_two u v (-1) (by norm_num)
    (by simpa using hquad)
  omega

/-- The local finite-power obstruction supplies a global defect as well. -/
-- Review role: MAIN | FiniteReturnSelection.higher_dimension_finite_kernel_defect
theorem higher_dimension_finite_kernel_defect (compact : Bool) {m : ℕ}
    (hm : 2 < m + 2) (u v : Fin (m + 2) → ℂ) (r : ℕ) (hr : 0 < r) :
    ∃ z w, kernel compact (m + 3) (((tangentGenerator u v) ^ r).mulVec z)
      (((tangentGenerator u v) ^ r).mulVec w) ≠ kernel compact (m + 3) z w := by
  obtain ⟨z, w, _, _, h⟩ := higher_dimension_finite_local_defect compact hm u v r hr 1 (by norm_num)
  exact ⟨z, w, h⟩

end Drk.FPL.FiniteReturnSelection
