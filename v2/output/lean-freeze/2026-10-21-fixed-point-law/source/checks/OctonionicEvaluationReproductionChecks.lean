-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicEvaluationReproduction

/-! The full value fiber is retained. Actual adjoint sections supply their
Gram automatically, so no separate Gram or reproduction hypothesis appears. -/
noncomputable section
open Drk.FPL
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointFiniteObstruction OctonionicEvaluationReproduction

example : Module.finrank ℝ Value = 8 := finrank_euclideanSpace_fin

-- Coordinate inputs in the full-action hypothesis cover every value vector.
example (v : Value) : ∃ q : Horizontal, euclidean q = v :=
  euclidean_surjective v

-- The unit column does not lie in the real line: a transverse label produces
-- a nonzero imaginary component. The proof may test 1 without preserving it.
example : coordinate
    (octMul (OctonionicCubicEndpoint.kernel (marker 0 (1/2)) (marker 1 (1/2)))
      OctonionicCubicEndpoint.one) 1 = -(64/289 : ℝ) := by
  rw [mul_one]
  norm_num [OctonionicCubicEndpoint.kernel, marker, axis, OctonionicCubicEndpoint.one,
    normSq, octMul, octConj, gram, cross, coordinate, Fin.sum_univ_succ]

-- All actual source evaluations may be defined only on the strict open ball.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : Ball → H →L[ℝ] Value)
    (hkernel : ∀ p q : Ball, ∀ v : Horizontal,
      E p ((E q).adjoint (euclidean v)) =
        euclidean (octMul (OctonionicCubicEndpoint.kernel p.val q.val) v)) : False := by
  exact no_evaluation_adjoint_kernel E hkernel

-- Only the seventeen unit columns are used, with no assumption on other
-- source labels, value vectors, sampling measures, or a primitive line.
example {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : X → H →L[ℝ] Value) (label : Packet → X)
    (hcolumn : ∀ a b : Packet,
      E (label a) ((E (label b)).adjoint (euclidean OctonionicCubicEndpoint.one)) =
        euclidean (OctonionicCubicEndpoint.kernel (probe a) (probe b))) : False := by
  exact no_unit_column_realization E label hcolumn

#print axioms euclidean_surjective
#print axioms unit_pairing
#print axioms unit_section_pairing
#print axioms no_unit_column_realization
#print axioms no_evaluation_adjoint_kernel
