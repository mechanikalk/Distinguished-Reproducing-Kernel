import Drk.Papers.NoFreeParameters.CompactKernelParseval

noncomputable section
open MeasureTheory
open scoped ENNReal
open Drk.FPL
open CompactKernelParseval

private def μ : Measure Unit := (1 / 4 : ℝ≥0∞) • Measure.dirac ()
private instance : IsFiniteMeasure μ := by constructor; norm_num [μ]
private def E : Unit → ℝ →L[ℝ] ℝ := fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem separates (u : ℝ) (h : ∀ x, E x u = 0) : u = 0 := by
  have hh := h ()
  norm_num [E] at hh
  exact hh

private theorem detects (x : Unit) : ∃ v, E x ((E x).adjoint v) ≠ 0 := by
  refine ⟨1, ?_⟩
  norm_num [E]

private theorem product_integrable (a b : Unit) :
    Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ := by
  simp only [EvaluationKernelReproduction.kernel, E]
  exact integrable_const _

private theorem kernel_return (a b : Unit) :
    (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
      EvaluationKernelReproduction.kernel E a b := by
  norm_num [μ, E, EvaluationKernelReproduction.kernel, integral_smul_measure, smul_smul]

-- Nonunit evaluator, nonunit diagonal and the SAME compensating measure.
-- Neither all-section energy integrability nor Parseval is an input.
example (u : ℝ) : Integrable (fun x => ‖E x u‖ ^ 2) μ ∧
    (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 :=
  parseval_of_convolution μ E separates (fun _ => continuous_of_discreteTopology)
    detects product_integrable kernel_return u

-- The convolution law now feeds the compact rank endpoint directly.
example : FiniteDimensional ℝ ℝ ∧
    (Module.finrank ℝ ℝ : ℝ) = (Module.finrank ℝ ℝ : ℝ) * ∫ _ : Unit, (4 : ℝ) ∂μ := by
  apply finite_and_dimension_of_convolution μ E (fun _ => 4) separates
    (fun _ => continuous_of_discreteTopology) (fun _ => by norm_num)
  · intro x v
    norm_num [E]
    ring
  · exact product_integrable
  · exact kernel_return

-- Actual RKHS specialization: the injected sections are the functions 2u.
-- The maintained Hilbert norm is still |u|; the kernel is consequently 4.
private instance : RKHS ℝ ℝ Unit ℝ where
  coeCLM := ContinuousLinearMap.pi E
  coeCLM_injective := by
    intro u v h
    have hh := congrFun h ()
    change 2 * u = 2 * v at hh
    linarith

private theorem rkhs_kernel (a b : Unit) : RKHS.kernel ℝ a b =
    EvaluationKernelReproduction.kernel E a b := by
  exact (kernel_eq_rkhs (H := ℝ) (V := ℝ) a b).symm

example (u : ℝ) : Integrable (fun x : Unit => ‖u x‖ ^ 2) μ ∧
    (∫ x : Unit, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  apply rkhs_parseval_of_convolution μ (fun _ => continuous_of_discreteTopology)
  · intro x
    simpa [rkhs_kernel, EvaluationKernelReproduction.kernel] using detects x
  · simpa only [rkhs_kernel] using product_integrable
  · simpa only [rkhs_kernel] using kernel_return

-- Kernel reproduction is sensitive to the specified sampling measure.
example : ¬ ((∫ x : Unit, EvaluationKernelReproduction.kernel E () x ∘L
    EvaluationKernelReproduction.kernel E x () ∂Measure.dirac ()) =
      EvaluationKernelReproduction.kernel E () ()) := by
  intro h
  have hh := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h
  norm_num [E, EvaluationKernelReproduction.kernel] at hh

-- Actual pointwise separation, rather than a prescribed coordinate count,
-- supplies density in any complete real value space.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    Dense (Submodule.span ℝ (Set.range (fun av : Unit × V =>
      ((fun _ : Unit => ContinuousLinearMap.id ℝ V) av.1).adjoint av.2)) : Set V) := by
  exact adjoint_sections_dense (fun _ : Unit => ContinuousLinearMap.id ℝ V)
    (fun u hu => by simpa using hu ())

#print axioms Drk.FPL.CompactKernelParseval.adjoint_sections_dense
#print axioms Drk.FPL.CompactKernelParseval.finite_measure_of_generator_energies
#print axioms Drk.FPL.CompactKernelParseval.finite_measure_of_convolution
#print axioms Drk.FPL.CompactKernelParseval.parseval_of_convolution
#print axioms Drk.FPL.CompactKernelParseval.finite_and_dimension_of_convolution
#print axioms Drk.FPL.CompactKernelParseval.kernel_eq_rkhs
#print axioms Drk.FPL.CompactKernelParseval.rkhs_parseval_of_convolution
