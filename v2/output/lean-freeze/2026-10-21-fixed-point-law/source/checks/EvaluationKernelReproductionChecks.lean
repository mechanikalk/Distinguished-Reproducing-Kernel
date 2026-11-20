import Drk.Papers.NoFreeParameters.EvaluationKernelReproduction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Literal operator convolution controls keep the actual evaluation, its
adjoint and the same measure. The invisible-direction example is only a
component test of algebraic-span scope, not a reproductive candidate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal
open Drk.FPL.EvaluationKernelReproduction

private def sampleMeasure : Measure Unit := (1/4 : ℝ≥0∞) • Measure.dirac ()
private instance : IsFiniteMeasure sampleMeasure := by
  constructor
  norm_num [sampleMeasure]
private def evaluation : Unit → ℝ →L[ℝ] ℝ := fun _ =>
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem kernel_value (a b : Unit) :
    kernel evaluation a b = (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  simp [kernel, evaluation]
  ring

private theorem product_value (a b x : Unit) :
    kernel evaluation a x ∘L kernel evaluation x b =
      (16 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  rw [kernel_value]
  apply ContinuousLinearMap.ext
  intro v
  simp
  ring

private theorem products_integrable (a b : Unit) :
    Integrable (fun x => kernel evaluation a x ∘L kernel evaluation x b) sampleMeasure := by
  simp only [product_value]
  exact integrable_const _

private theorem products_return (a b : Unit) :
    (∫ x, kernel evaluation a x ∘L kernel evaluation x b ∂sampleMeasure) =
      kernel evaluation a b := by
  simp_rw [product_value]
  rw [kernel_value]
  norm_num [sampleMeasure, smul_smul]

-- Exact convolution holds with non-unit K(0,0)=4: no origin normalization is being inserted.
example : kernel evaluation () () = (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
    (∫ x, kernel evaluation () x ∘L kernel evaluation x () ∂sampleMeasure) =
      kernel evaluation () () := ⟨kernel_value _ _, products_return _ _⟩

-- The cross-Gram value is negative and belongs to the same full convolution identity.
example : Integrable (fun x => inner ℝ (evaluation x ((evaluation ()).adjoint 2))
      (evaluation x ((evaluation ()).adjoint (-3)))) sampleMeasure ∧
    (∫ x, inner ℝ (evaluation x ((evaluation ()).adjoint 2))
      (evaluation x ((evaluation ()).adjoint (-3))) ∂sampleMeasure) = -24 := by
  have h := sections_gram_of_convolution sampleMeasure evaluation () ()
    (products_integrable _ _) (products_return _ _) 2 (-3)
  have hr : inner ℝ ((evaluation ()).adjoint 2) ((evaluation ()).adjoint (-3)) = (-24 : ℝ) := by
    norm_num [evaluation, RCLike.inner_apply]
  exact ⟨h.1, h.2.trans hr⟩

-- An actual finite nonorthogonal combination is included by the span induction.
example : Integrable (fun x => ‖evaluation x (8 : ℝ)‖^2) sampleMeasure ∧
    (∫ x, ‖evaluation x (8 : ℝ)‖^2 ∂sampleMeasure) = 64 := by
  have h2 : (evaluation ()).adjoint 2 ∈ generatedSpan evaluation :=
    Submodule.subset_span ⟨((), 2), rfl⟩
  have h1 : (evaluation ()).adjoint 1 ∈ generatedSpan evaluation :=
    Submodule.subset_span ⟨((), 1), rfl⟩
  have hc := (generatedSpan evaluation).sub_mem
    ((generatedSpan evaluation).smul_mem (3 : ℝ) h2)
    ((generatedSpan evaluation).smul_mem (2 : ℝ) h1)
  have he : (3 : ℝ) • (evaluation ()).adjoint (2 : ℝ) -
      (2 : ℝ) • (evaluation ()).adjoint (1 : ℝ) = (8 : ℝ) := by norm_num [evaluation]
  rw [he] at hc
  have h := span_parseval_of_convolution sampleMeasure evaluation
    products_integrable products_return hc
  refine ⟨h.1, h.2.trans ?_⟩
  norm_num

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def axisEvaluation : Unit → Plane →L[ℝ] ℝ := fun _ => EuclideanSpace.proj 0

private theorem axis_adjoint (r : ℝ) :
    (axisEvaluation ()).adjoint r = EuclideanSpace.single 0 r := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ r (u 0) = inner ℝ (EuclideanSpace.single (0 : Fin 2) r) u
  rw [EuclideanSpace.inner_single_left, RCLike.inner_apply]
  simp [mul_comm]

private theorem axis_kernel (a b : Unit) :
    kernel axisEvaluation a b = ContinuousLinearMap.id ℝ ℝ := by
  cases a
  cases b
  apply ContinuousLinearMap.ext
  intro r
  change axisEvaluation () ((axisEvaluation ()).adjoint r) = r
  rw [axis_adjoint]
  simp [axisEvaluation]

-- Literal reproduction alone does not turn an invisible ambient direction into a section.
example :
    (∀ a b : Unit, (∫ x, kernel axisEvaluation a x ∘L kernel axisEvaluation x b
      ∂Measure.dirac ()) = kernel axisEvaluation a b) ∧
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉ generatedSpan axisEvaluation := by
  have hr (a b : Unit) : (∫ x, kernel axisEvaluation a x ∘L kernel axisEvaluation x b
      ∂Measure.dirac ()) = kernel axisEvaluation a b := by simp [axis_kernel]
  refine ⟨hr, ?_⟩
  intro hu
  have h := span_parseval_of_convolution (Measure.dirac ()) axisEvaluation
    (fun a b => by simp only [axis_kernel]; exact integrable_const _) hr hu
  have he := h.2
  norm_num [axisEvaluation] at he

-- Keeping E=2id but replacing its sampling measure by unit mass breaks literal return.
example : ¬ ((∫ x : Unit, kernel evaluation () x ∘L kernel evaluation x ()
    ∂Measure.dirac ()) = kernel evaluation () ()) := by
  intro h
  have he := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h
  norm_num [product_value, kernel_value] at he

#print axioms Drk.FPL.EvaluationKernelReproduction.kernel_pairing
#print axioms Drk.FPL.EvaluationKernelReproduction.sections_gram_of_convolution
#print axioms Drk.FPL.EvaluationKernelReproduction.span_gram_of_convolution
#print axioms Drk.FPL.EvaluationKernelReproduction.span_parseval_of_convolution
