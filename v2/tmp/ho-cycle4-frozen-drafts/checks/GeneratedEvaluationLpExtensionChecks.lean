import Drk.Papers.NoFreeParameters.GeneratedEvaluationLpExtension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! An infinite counting measure is retained throughout. Only the zero
sample reads this one-dimensional carrier, so global detection and finite
measure are deliberately unavailable. This is an analytic component test,
not a candidate realization or field-selection claim. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
open Drk.FPL.GeneratedEvaluationLpExtension
open Drk.FPL.EvaluationKernelReproduction

private def evaluation (n : ℕ) : ℝ →L[ℝ] ℝ :=
  if n = 0 then ContinuousLinearMap.id ℝ ℝ else 0

private theorem separates (u : ℝ) (hu : ∀ n, evaluation n u = 0) : u = 0 := by
  simpa [evaluation] using hu 0

private theorem kernel_value (a b : ℕ) :
    kernel evaluation a b =
      if a = 0 ∧ b = 0 then ContinuousLinearMap.id ℝ ℝ else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [kernel, evaluation, ha, hb]

private theorem product_value (a b x : ℕ) :
    kernel evaluation a x ∘L kernel evaluation x b =
      if x = 0 then kernel evaluation a b else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hx : x = 0 <;>
    simp [kernel_value, ha, hb, hx]

private theorem products_integrable (a b : ℕ) :
    Integrable (fun x => kernel evaluation a x ∘L kernel evaluation x b) Measure.count := by
  simp_rw [product_value]
  rw [integrable_count_iff]
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [hn]

private theorem products_return (a b : ℕ) :
    (∫ x, kernel evaluation a x ∘L kernel evaluation x b ∂Measure.count) =
      kernel evaluation a b := by
  rw [integral_countable (products_integrable a b)]
  simp [product_value]

private theorem sections_measurable (a : ℕ) (v : ℝ) :
    AEStronglyMeasurable (fun x => evaluation x ((evaluation a).adjoint v)) Measure.count := by
  exact (measurable_of_countable _).aestronglyMeasurable

-- The maintained measure really is infinite; no finite-measure instance can apply.
example : (Measure.count : Measure ℕ) Set.univ = ∞ :=
  Measure.count_apply_infinite Set.infinite_univ

-- Literal same-kernel convolution yields all-vector energy on that infinite measure.
example (u : ℝ) : Integrable (fun n => ‖evaluation n u‖ ^ 2) Measure.count ∧
    (∫ n, ‖evaluation n u‖ ^ 2 ∂Measure.count) = ‖u‖ ^ 2 :=
  parseval_of_convolution Measure.count evaluation separates products_integrable products_return u

-- The actual full-valued evaluator, not an abstract embedding, represents the L2 map.
example (u : ℝ) :
    evaluationIsometry Measure.count evaluation separates products_integrable products_return
      sections_measurable u =ᵐ[Measure.count] (fun n => evaluation n u) :=
  evaluationIsometry_ae Measure.count evaluation separates products_integrable products_return
    sections_measurable u

-- The same constructed map preserves the original carrier norm without normalization.
example (u : ℝ) :
    ‖evaluationIsometry Measure.count evaluation separates products_integrable products_return
      sections_measurable u‖ = ‖u‖ :=
  (evaluationIsometry Measure.count evaluation separates products_integrable products_return
    sections_measurable).norm_map u

-- Any norm-convergent presentation converges in L2 to its actual evaluated section.
example (s : ℕ → ℝ) (u : ℝ) (hs : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun n => evaluationIsometry Measure.count evaluation separates products_integrable
      products_return sections_measurable (s n)) atTop
      (𝓝 (evaluationIsometry Measure.count evaluation separates products_integrable products_return
        sections_measurable u)) :=
  (evaluationIsometry_realizes_limits Measure.count evaluation separates products_integrable
    products_return sections_measurable s u hs).1

#print axioms Drk.FPL.GeneratedEvaluationLpExtension.parseval_of_dense_submodule
#print axioms Drk.FPL.GeneratedEvaluationLpExtension.parseval_of_convolution
#print axioms Drk.FPL.GeneratedEvaluationLpExtension.aestronglyMeasurable_of_adjoint_sections
#print axioms Drk.FPL.GeneratedEvaluationLpExtension.evaluation_memLp
#print axioms Drk.FPL.GeneratedEvaluationLpExtension.evaluationIsometry
#print axioms Drk.FPL.GeneratedEvaluationLpExtension.evaluationIsometry_ae
#print axioms Drk.FPL.GeneratedEvaluationLpExtension.evaluationIsometry_realizes_limits
