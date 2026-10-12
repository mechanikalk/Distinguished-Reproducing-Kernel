import Drk.Papers.NoFreeParameters.CompactCubicEvaluationFiber

noncomputable section
open Drk.FPL.CompactCubicEvaluationFiber Drk.FPL.CompactCubicSections
open Drk.FPL.CompactCubicKernelLift

-- Both chart origins have a genuine two-dimensional REAL value quotient;
-- secondEvaluation 0 is the point absent from the first affine chart.
example :
    Module.finrank ℝ (sectionSpace ⧸ LinearMap.ker (evaluation 0)) = 2 ∧
    Module.finrank ℝ (sectionSpace ⧸ LinearMap.ker (secondEvaluation 0)) = 2 :=
  ⟨fiber_finrank 0, second_fiber_finrank 0⟩

-- Every prescribed scalar is obtained from the complete section carrier,
-- including pure imaginary values at the second chart's origin.
example : ∃ f : sectionSpace, secondEvaluation 0 f = Complex.I :=
  secondEvaluation_surjective 0 Complex.I

-- The transition is assembled from quotient equivalences, and its quarter
-- circle value is the cubic multiplier -i, not the degree-one multiplier i.
example (a : ℂ) : chartTransition Complex.I Complex.I_ne_zero a = -Complex.I * a := by
  rw [chartTransition_apply]
  norm_num [pow_succ]

-- Applying inverse overlap coordinates reverses the same quotient transition.
example (x : ℂ) (hx : x ≠ 0) (a : ℂ) :
    chartTransition x hx (chartTransition x⁻¹ (inv_ne_zero hx) a) = a := by
  rw [chartTransition_apply, chartTransition_apply, ← mul_assoc,
    Drk.FPL.CompactKernelChartTransition.transition_inverse x hx, one_mul]

-- Even a merely real-linear map is uniquely pinned when it transports ALL
-- actual evaluations; complex linearity was not a premise of uniqueness.
example (x : ℂ) (hx : x ≠ 0) (T S : ℂ →ₗ[ℝ] ℂ)
    (hT : ∀ f : sectionSpace, T (secondEvaluation x⁻¹ f) = evaluation ![x, 0] f)
    (hS : ∀ f : sectionSpace, S (secondEvaluation x⁻¹ f) = evaluation ![x, 0] f) :
    T = S := by
  ext a
  rw [chart_transition_unique x hx T hT, chart_transition_unique x hx S hS]

-- Point transport is supplied by the already calculated actual quarter
-- label action; its carrier action maps the corresponding zero evaluations.
example (z : Vec) (f : sectionSpace) :
    lift quarterLabels quarterLabels_preservesKernel f ∈
      LinearMap.ker (evaluation (quarterLabels z)) ↔
      f ∈ LinearMap.ker (evaluation z) :=
  lift_radical_iff quarterLabels quarterLabels_preservesKernel z f

-- Quotient identification reproduces evaluation, not a derivative through
-- a pointwise limit or an assumed small subspace of the full carrier.
example (z : Vec) (f : sectionSpace) :
    fiberEquiv z (Submodule.Quotient.mk f) = (f : Vec → ℂ) z := by
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

#print axioms evaluation_surjective
#print axioms secondEvaluation_surjective
#print axioms fiber_finrank
#print axioms second_fiber_finrank
#print axioms chart_evaluation
#print axioms chart_radical_eq
#print axioms chartTransition_apply
#print axioms chart_transition_unique
#print axioms lift_radical_iff
