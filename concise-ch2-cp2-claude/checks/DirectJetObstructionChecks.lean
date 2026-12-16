import Drk.Papers.NoFreeParameters.DirectJetObstruction

/-!
Direct quadratic-jet obstruction checks. The CH3 and CH4 assertions quantify
over every displacement pair, and do not assert a whole-state kernel defect.
The concrete CH3 calculation also checks the scalar, sign, and pointwise
evaluation of an explicit residual.
-/

noncomputable section
namespace Drk.Audit.DirectJetObstruction

open Drk.FPL Drk.FPL.KernelJetCarrier Drk.FPL.KernelJetGenerator
open Drk.FPL.CommutatorSelection Drk.FPL.DirectJetObstruction

private theorem ch3_residual (u v : Fin 3 → ℂ) :
    ∃ x z : Fin 3 → ℂ,
      generator (tangentGenerator u v) (generator (tangentGenerator u v) (jet 4 x)) z -
        ((-1 : ℝ) • jet 4 x) z ≠ 0 :=
  exists_canonical_jet_quadratic_residual u v (-1) (by norm_num)

private theorem ch4_residual (u v : Fin 4 → ℂ) (c : ℝ) (hc : c ≠ 0) :
    ∃ x z : Fin 4 → ℂ, ‖z‖ < 1 ∧
      generator (tangentGenerator u v) (generator (tangentGenerator u v) (jet 5 x)) z -
        (c • jet 5 x) z ≠ 0 :=
  exists_local_jet_quadratic_residual 5 (by norm_num) u v c hc 1 (by norm_num)

private def first : Fin 3 → ℂ := ![1, 0, 0]
private def second : Fin 3 → ℂ := ![0, 1, 0]
private def third : Fin 3 → ℂ := ![0, 0, 1 / 2]

-- The residual is computed at a point strictly inside the ball chart.
private theorem concrete_ch3_residual :
    generator (tangentGenerator first second)
      (generator (tangentGenerator first second) (jet 4 third)) third -
        ((-1 : ℝ) • jet 4 third) third = 1 := by
  have hzero : (tangentGenerator first second).mulVec third = 0 := by
    ext i
    fin_cases i <;>
      norm_num [tangentGenerator, pairBlock, first, second, third,
        Matrix.trace, Matrix.diag, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [generator_intertwines_jet, generator_intertwines_jet, hzero, Matrix.mulVec_zero]
  norm_num [jet, overlap, third, Fin.sum_univ_succ, Complex.real_smul, map_ofNat]

#print axioms matrix_quadratic_failure
#print axioms exists_jet_quadratic_residual
#print axioms exists_canonical_jet_quadratic_residual
#print axioms exists_local_jet_quadratic_residual
#print axioms ch3_residual
#print axioms ch4_residual
#print axioms concrete_ch3_residual

end Drk.Audit.DirectJetObstruction
