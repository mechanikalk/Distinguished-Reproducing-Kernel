-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Audit of one proposed inference, not a DRK counterexample.

A positive kernel need not reproduce by a scalar-weighted integral over its
own point set. On two points, K = [[2,1],[1,2]] is positive definite, but
K diag(d) K = K has no solution, even allowing signed real weights.
The RKHS pairing and basis-indexed representations remain available.
-/

namespace Drk.DRK.PointMeasureObstruction

-- Review role: DIAGNOSTIC | PointMeasureObstruction.finiteKernel
def finiteKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + Matrix.vecMulVec (fun _ => 1) (star (fun _ => 1))

-- Review role: DIAGNOSTIC | PointMeasureObstruction.finiteKernel_posDef
theorem finiteKernel_posDef : finiteKernel.PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star (fun _ => (1 : ℝ)))

-- Review role: DIAGNOSTIC | PointMeasureObstruction.no_diagonal_reproduction
theorem no_diagonal_reproduction (d : Fin 2 → ℝ) :
    finiteKernel * Matrix.diagonal d * finiteKernel ≠ finiteKernel := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  norm_num [finiteKernel, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec,
    Matrix.diagonal] at h00 h01 h11
  linarith

end Drk.DRK.PointMeasureObstruction
