import Drk.Papers.NoFreeParameters.CompactEvaluationFiniteness
import Drk.Papers.NoFreeParameters.EvaluationKernelReproduction
import Drk.Papers.NoFreeParameters.GeneratedEvaluationParseval
import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
From literal reproduction of the SAME evaluation kernel to Parseval on
the compact generated section carrier. Pointwise separation supplies
density; it is not inferred for an unrelated whole-state Hilbert space.
All spaces are real Hilbert spaces and the value fiber is retained whole.
-/

noncomputable section
namespace Drk.FPL.CompactKernelParseval
open MeasureTheory Set Submodule

variable {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Evaluations that separate actual sections generate a dense adjoint
section span. This rules out invisible whole-state summands explicitly. -/
-- Review role: BRIDGE | CompactKernelParseval.adjoint_sections_dense
theorem adjoint_sections_dense (E : X → H →L[ℝ] V)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0) :
    Dense (Submodule.span ℝ (Set.range (fun av : X × V =>
      (E av.1).adjoint av.2)) : Set H) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  apply hseparate u
  intro x
  apply ext_inner_left ℝ
  intro v
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
  apply Submodule.inner_right_of_mem_orthogonal _ hu
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨(x, v), rfl⟩

variable [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]

/-- To make the SAME measure finite it suffices to integrate actual
adjoint-section energies. Parseval on the entire carrier is not needed. -/
-- Review role: BRIDGE | CompactKernelParseval.finite_measure_of_generator_energies
theorem finite_measure_of_generator_energies [Nontrivial V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hint : ∀ a v, Integrable (fun x => ‖E x ((E a).adjoint v)‖ ^ 2) μ)
    (hpos : ∀ x, 0 < D x)
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v) : IsFiniteMeasure μ := by
  apply CompactReproductionMeasure.finite_of_detecting_energies μ
    (fun av : X × V => fun x => ‖E x ((E av.1).adjoint av.2)‖ ^ 2)
    (fun av => henergy _) (fun _ _ => sq_nonneg _) _ (fun av => hint av.1 av.2)
  intro x
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨(x, v), sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
  rw [hdiag]
  exact smul_ne_zero (hpos x).ne' hv

/-- Literal convolution supplies the integrable detecting energies needed
for finiteness of the SAME compact sampling measure. -/
-- Review role: BRIDGE | CompactKernelParseval.finite_measure_of_convolution
theorem finite_measure_of_convolution
    (μ : Measure X) (E : X → H →L[ℝ] V)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hdetect : ∀ x, ∃ v, E x ((E x).adjoint v) ≠ 0)
    (hint : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
        EvaluationKernelReproduction.kernel E a b) : IsFiniteMeasure μ := by
  apply CompactReproductionMeasure.finite_of_detecting_energies μ
    (fun av : X × V => fun x => ‖E x ((E av.1).adjoint av.2)‖ ^ 2)
    (fun av => henergy _) (fun _ _ => sq_nonneg _) _ _
  · intro x
    obtain ⟨v, hv⟩ := hdetect x
    exact ⟨(x, v), sq_pos_of_pos (norm_pos_iff.mpr hv)⟩
  · intro av
    exact (EvaluationKernelReproduction.span_parseval_of_convolution μ E hint hreturn
      (Submodule.subset_span ⟨av, rfl⟩)).1

/-- The full Parseval identity is derived from literal kernel reproduction,
not assumed on the carrier. Density comes from pointwise separation,
finite measure from detecting sections, and the bound from compact energies.
Neither source nor value dimension is assumed finite. -/
-- Review role: MAIN | CompactKernelParseval.parseval_of_convolution
theorem parseval_of_convolution
    (μ : Measure X) (E : X → H →L[ℝ] V)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hdetect : ∀ x, ∃ v, E x ((E x).adjoint v) ≠ 0)
    (hint : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
        EvaluationKernelReproduction.kernel E a b) :
    ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ ∧
      (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  letI := finite_measure_of_convolution μ E henergy hdetect hint hreturn
  obtain ⟨C, hC, hbound⟩ := CompactEvaluationUniformBound.uniform_operator_bound E henergy
  exact GeneratedEvaluationParseval.parseval_of_dense_submodule μ E C hC hbound
    (EvaluationKernelReproduction.generatedSpan E) (adjoint_sections_dense E hseparate)
    (fun _ hu => (EvaluationKernelReproduction.span_parseval_of_convolution
      μ E hint hreturn hu).1)
    (fun _ hu => (EvaluationKernelReproduction.span_parseval_of_convolution
      μ E hint hreturn hu).2)

/-- For a finite nonzero actual value fiber the literal reproduction law
now gives the exact compact rank balance without a separate Parseval premise. -/
-- Review role: MAIN | CompactKernelParseval.finite_and_dimension_of_convolution
theorem finite_and_dimension_of_convolution [FiniteDimensional ℝ V] [Nontrivial V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hpos : ∀ x, 0 < D x)
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v)
    (hint : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
        EvaluationKernelReproduction.kernel E a b) :
    FiniteDimensional ℝ H ∧
      (Module.finrank ℝ H : ℝ) = (Module.finrank ℝ V : ℝ) * ∫ x, D x ∂μ := by
  have hdetect : ∀ x, ∃ v, E x ((E x).adjoint v) ≠ 0 := by
    intro x
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨v, ?_⟩
    rw [hdiag]
    exact smul_ne_zero (hpos x).ne' hv
  have hp := parseval_of_convolution μ E hseparate henergy hdetect hint hreturn
  exact CompactEvaluationFiniteness.compact_return_finite_and_dimension μ E D
    henergy (fun u => (hp u).1) (fun u => (hp u).2) hpos hdiag

section RKHS
variable [RKHS ℝ H X V]

/-- The actual full-valued RKHS point evaluation, with its maintained norm. -/
-- Review role: SUPPORT | CompactKernelParseval.rkhsEvaluation
def rkhsEvaluation (x : X) : H →L[ℝ] V :=
  ContinuousLinearMap.proj x ∘L RKHS.coeCLM ℝ

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] in
/-- This is the existing RKHS kernel, not a substitute Gram kernel. -/
-- Review role: BRIDGE | CompactKernelParseval.kernel_eq_rkhs
theorem kernel_eq_rkhs (a b : X) :
    EvaluationKernelReproduction.kernel (rkhsEvaluation (H := H) (V := V)) a b =
      RKHS.kernel H a b := by
  simp [EvaluationKernelReproduction.kernel, rkhsEvaluation, RKHS.kernel, RKHS.kerFun]

/-- For an actual RKHS, pointwise separation is structural. Literal
convolution under the specified measure therefore supplies Parseval on
every section, with no independent density or finite-rank hypothesis. -/
-- Review role: MAIN | CompactKernelParseval.rkhs_parseval_of_convolution
theorem rkhs_parseval_of_convolution
    (μ : Measure X)
    (henergy : ∀ u : H, Continuous (fun x => ‖u x‖ ^ 2))
    (hdetect : ∀ x, ∃ v, RKHS.kernel H x x v ≠ 0)
    (hint : ∀ a b, Integrable (fun x => RKHS.kernel H a x ∘L RKHS.kernel H x b) μ)
    (hreturn : ∀ a b, (∫ x, RKHS.kernel H a x ∘L RKHS.kernel H x b ∂μ) =
      RKHS.kernel H a b) :
    ∀ u : H, Integrable (fun x => ‖u x‖ ^ 2) μ ∧
      (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  let E := rkhsEvaluation (H := H) (V := V) (X := X)
  have hsep : ∀ u, (∀ x, E x u = 0) → u = 0 := by
    intro u hu
    apply RKHS.ext
    intro x
    simpa [E, rkhsEvaluation] using hu x
  have hk : ∀ a b, EvaluationKernelReproduction.kernel E a b = RKHS.kernel H a b :=
    kernel_eq_rkhs
  apply parseval_of_convolution μ E hsep henergy
  · intro x
    simpa only [← hk x x, EvaluationKernelReproduction.kernel,
      ContinuousLinearMap.comp_apply] using hdetect x
  · simpa only [hk] using hint
  · simpa only [hk] using hreturn

end RKHS

end Drk.FPL.CompactKernelParseval
