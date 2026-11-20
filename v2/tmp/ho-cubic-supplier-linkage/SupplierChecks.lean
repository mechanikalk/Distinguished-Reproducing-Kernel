import Drk.Papers.NoFreeParameters.QuaternionicCubicSupplierConnection
import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicEvaluation

noncomputable section
open Quaternion Drk.FPL

-- At the same real half-radius, the implemented compact evaluation has
-- coefficient 27/8. It cannot supply the inverse-cubic coefficient 8.
example :
    QuaternionicWeightedCubicEvaluation.evaluation ((Real.sqrt (1 / 2) : ℝ) : ℍ)
      ((QuaternionicWeightedCubicEvaluation.evaluation
        ((Real.sqrt (1 / 2) : ℝ) : ℍ)).adjoint (1 : ℍ)) = (((27 / 8 : ℝ)) : ℍ) := by
  rw [QuaternionicWeightedCubicEvaluation.evaluation_diagonal]
  have h : normSq (((Real.sqrt (1 / 2)) : ℝ) : ℍ) = 1 / 2 := by
    rw [Quaternion.normSq_coe, Real.sq_sqrt (by norm_num)]
  rw [h]
  rw [← Quaternion.coe_mul_eq_smul]
  norm_num

-- The Casimir source contains all four bidegrees of homogeneous cubics
-- on C^2 plus C^2, rather than the ten-dimensional CH2 source.
example : Module.finrank ℂ QuaternionicCubicOriginCasimir.Cubic = 20 := by
  simp [QuaternionicCubicOriginCasimir.Cubic, QuaternionicCubicOriginCasimir.Spin,
    Module.finrank_pi_fintype, Fin.sum_univ_succ]
