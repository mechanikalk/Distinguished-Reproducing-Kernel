import Drk.Papers.NoFreeParameters.CompactKernelChartTransition
import Drk.Papers.NoFreeParameters.CompactCubicKernelLift
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Evaluation fibers derived from the COMPLETE actual compact cubic carrier.
The real quotient by the sections vanishing at a point is two-dimensional:
evaluation is onto, as calculated using sections already in the carrier.
On the two actual projective charts the vanishing subspaces agree and the
induced coordinate transition is uniquely multiplication by x^3. No selected
invariant two-plane, rank hypothesis, or independently supplied fiber map is
used in those calculations.

The geometric lift of an exact label symmetry also transports these actual
evaluation radicals. This concerns the existing complex-valued kernel,
regarded over the real numbers; it does not identify a different candidate's
evaluation fibers, supply H/O compact-base charts, or derive their descent
from abstract common-limit existence.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicEvaluationFiber

open CompactCubicSections CompactKernelChartTransition

/-- Point evaluation on the full section carrier, retaining only real linearity. -/
-- Review role: SUPPORT | CompactCubicEvaluationFiber.evaluation
def evaluation (z : Vec) : sectionSpace →ₗ[ℝ] ℂ :=
  ((LinearMap.proj z).comp sectionSpace.subtype).restrictScalars ℝ

private def homogeneousEvaluation (Z : Fin 3 → ℂ) : (Fin 10 → ℂ) →ₗ[ℂ] ℂ where
  toFun c := homogeneousCubic c Z
  map_add' c d := by
    simp [homogeneousCubic, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [homogeneousCubic, Finset.mul_sum, mul_assoc]

/-- The second chart's coefficient is evaluated from the SAME homogeneous section. -/
-- Review role: SUPPORT | CompactCubicEvaluationFiber.secondEvaluation
def secondEvaluation (y : ℂ) : sectionSpace →ₗ[ℝ] ℂ :=
  ((homogeneousEvaluation ![y, 1, 0]).comp coordinateEquiv.symm.toLinearMap).restrictScalars ℝ

private theorem homogeneous_single (i : Fin 10) (a : ℂ) (Z : Fin 3 → ℂ) :
    homogeneousCubic (Pi.single i a) Z =
      a * (Z 0) ^ (3 - firstDegree i - secondDegree i) *
        (Z 1) ^ firstDegree i * (Z 2) ^ secondDegree i := by
  classical
  unfold homogeneousCubic
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The actual constant sections make every affine evaluation onto. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.evaluation_surjective
theorem evaluation_surjective (z : Vec) : Function.Surjective (evaluation z) := by
  intro a
  refine ⟨coordinateEquiv (Pi.single 0 a), ?_⟩
  change synthesis (Pi.single 0 a) z = a
  rw [← homogeneousCubic_affine, homogeneous_single]
  simp [firstDegree, secondDegree]

/-- The Z1^3 section makes evaluation onto in the second chart as well,
including the point excluded from the first affine chart. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.secondEvaluation_surjective
theorem secondEvaluation_surjective (y : ℂ) :
    Function.Surjective (secondEvaluation y) := by
  intro a
  refine ⟨coordinateEquiv (Pi.single 3 a), ?_⟩
  change homogeneousCubic (coordinateEquiv.symm (coordinateEquiv (Pi.single 3 a)))
    ![y, 1, 0] = a
  rw [LinearEquiv.symm_apply_apply, homogeneous_single]
  change a * y ^ (3 - 3 - 0) * (1 : ℂ) ^ 3 * (0 : ℂ) ^ 0 = a
  norm_num

/-- The fiber is a quotient of all sections, not a chosen subspace of them. -/
-- Review role: SUPPORT | CompactCubicEvaluationFiber.fiberEquiv
def fiberEquiv (z : Vec) :
    (sectionSpace ⧸ LinearMap.ker (evaluation z)) ≃ₗ[ℝ] ℂ :=
  (evaluation z).quotKerEquivOfSurjective (evaluation_surjective z)

/-- The real rank-two value fiber is calculated, despite the full carrier
having ten complex dimensions. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.fiber_finrank
theorem fiber_finrank (z : Vec) :
    Module.finrank ℝ (sectionSpace ⧸ LinearMap.ker (evaluation z)) = 2 := by
  rw [(fiberEquiv z).finrank_eq]
  exact Complex.finrank_real_complex

-- Review role: MAIN | CompactCubicEvaluationFiber.second_fiber_finrank
theorem second_fiber_finrank (y : ℂ) :
    Module.finrank ℝ (sectionSpace ⧸ LinearMap.ker (secondEvaluation y)) = 2 := by
  rw [((secondEvaluation y).quotKerEquivOfSurjective
    (secondEvaluation_surjective y)).finrank_eq]
  exact Complex.finrank_real_complex

/-- Exact chart evaluation identity for every element of the full carrier. -/
-- Review role: BRIDGE | CompactCubicEvaluationFiber.chart_evaluation
theorem chart_evaluation (x : ℂ) (hx : x ≠ 0) (f : sectionSpace) :
    evaluation ![x, 0] f = x ^ 3 * secondEvaluation x⁻¹ f :=
  section_chart_transition f x hx

/-- Both local evaluations have the same vanishing sections on the overlap.
Thus their coordinate readouts represent the SAME quotient fiber. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.chart_radical_eq
theorem chart_radical_eq (x : ℂ) (hx : x ≠ 0) :
    LinearMap.ker (evaluation ![x, 0]) = LinearMap.ker (secondEvaluation x⁻¹) := by
  ext f
  simp only [LinearMap.mem_ker, chart_evaluation x hx, mul_eq_zero]
  simp [pow_ne_zero 3 hx]

/-- Construct the invertible real chart transition through the common
evaluation quotient; no fiber map is supplied. -/
-- Review role: SUPPORT | CompactCubicEvaluationFiber.chartTransition
def chartTransition (x : ℂ) (hx : x ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  ((secondEvaluation x⁻¹).quotKerEquivOfSurjective
      (secondEvaluation_surjective x⁻¹)).symm |>.trans
    ((Submodule.quotEquivOfEq _ _ (chart_radical_eq x hx).symm).trans
      (fiberEquiv ![x, 0]))

/-- The constructed quotient transition has exactly the calculated cubic
coefficient law for every value, not just the origin section. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.chartTransition_apply
theorem chartTransition_apply (x : ℂ) (hx : x ≠ 0) (a : ℂ) :
    chartTransition x hx a = x ^ 3 * a := by
  obtain ⟨f, hf⟩ := secondEvaluation_surjective x⁻¹ a
  rw [← hf]
  simp only [chartTransition, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, fiberEquiv,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact chart_evaluation x hx f

/-- Surjectivity derives the coefficient action of ANY real-linear map
identifying all the actual section evaluations. The map was not assumed
complex-linear or scalar, and the result determines it uniquely. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.chart_transition_unique
theorem chart_transition_unique (x : ℂ) (hx : x ≠ 0)
    (T : ℂ →ₗ[ℝ] ℂ)
    (hT : ∀ f : sectionSpace, T (secondEvaluation x⁻¹ f) = evaluation ![x, 0] f)
    (a : ℂ) : T a = x ^ 3 * a := by
  obtain ⟨f, hf⟩ := secondEvaluation_surjective x⁻¹ a
  rw [← hf, hT f, chart_evaluation x hx]

/-- The calculated pullback transports the actual evaluation radical.
Only literal preservation of the SAME kernel and the label equivalence
enter; no independent finite-dimensional lift or radical covariance is given. -/
-- Review role: MAIN | CompactCubicEvaluationFiber.lift_radical_iff
theorem lift_radical_iff (e : Vec ≃ Vec)
    (hK : CompactCubicKernelLift.PreservesKernel e) (z : Vec) (f : sectionSpace) :
    CompactCubicKernelLift.lift e hK f ∈ LinearMap.ker (evaluation (e z)) ↔
      f ∈ LinearMap.ker (evaluation z) := by
  simp only [LinearMap.mem_ker]
  change (f : Vec → ℂ) (e.symm (e z)) = 0 ↔ (f : Vec → ℂ) z = 0
  rw [e.symm_apply_apply]

end Drk.FPL.CompactCubicEvaluationFiber
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
