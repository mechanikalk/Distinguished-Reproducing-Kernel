import Drk.Papers.NoFreeParameters.CommutatorSelection
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
Paper extract: conjugation covariance of the pair block and its full
trace-corrected tangent generator. The retained formulas and proof bodies
are unchanged; independent pair-flow and iteration machinery is omitted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.IntrinsicGeneratorRecursion

open Matrix CommutatorSelection

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem pairBlock_outer (u v : n → ℂ) :
    pairBlock u v = vecMulVec u (star v) - vecMulVec v (star u) := rfl

omit [DecidableEq n] in
/-- The pair block transforms by the same matrix on both displacements. -/
-- Review role: SUPPORT | IntrinsicGeneratorRecursion.pairBlock_covariance
theorem pairBlock_covariance (U : Matrix n n ℂ) (u v : n → ℂ) :
    pairBlock (U.mulVec u) (U.mulVec v) = U * pairBlock u v * U.conjTranspose := by
  simp only [pairBlock_outer, star_mulVec, mul_sub, sub_mul, mul_vecMulVec,
    vecMulVec_mul]

/-- Unitarity preserves the trace correction in the full tangent action. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecursion.tangentGenerator_covariance
theorem tangentGenerator_covariance (U : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) (u v : n → ℂ) :
    tangentGenerator (U.mulVec u) (U.mulVec v) =
      U * tangentGenerator u v * U.conjTranspose := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have ht : (U * pairBlock u v * U.conjTranspose).trace = (pairBlock u v).trace := by
    rw [trace_mul_cycle, hU, one_mul]
  simp only [tangentGenerator, pairBlock_covariance, ht, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, hU']

end Drk.FPL.IntrinsicGeneratorRecursion
