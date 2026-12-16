import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Literal real operator-valued reproduction supplies the Gram identity on the
actual adjoint evaluation sections, then Parseval on their algebraic span.
The kernel is defined by the SAME E_a E_b* and the convolution uses the SAME
measure. No finite dimension, value-scalar category, all-vector Gram premise,
or derivative/integral interchange is used.

Bochner integrability of the operator products and their literal reproduction
are explicit hypotheses. Extension to the closed carrier needs its separate
analytic continuity argument; this module supplies the finite-span input.
-/
noncomputable section
namespace Drk.FPL.EvaluationKernelReproduction
open MeasureTheory

variable {X H V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The literal evaluation-adjoint kernel. -/
-- Review role: SUPPORT | EvaluationKernelReproduction.kernel
def kernel (E : X → H →L[ℝ] V) (a b : X) : V →L[ℝ] V :=
  E a ∘L (E b).adjoint

/-- Finite real linear combinations of actual adjoint evaluation sections. -/
-- Review role: SUPPORT | EvaluationKernelReproduction.generatedSpan
def generatedSpan (E : X → H →L[ℝ] V) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (fun av : X × V => (E av.1).adjoint av.2))

omit [MeasurableSpace X] in
/-- Adjointness converts the literal ordered convolution to a real section
Gram integrand, without replacing its value carrier by a scalar model. -/
-- Review role: MAIN | EvaluationKernelReproduction.kernel_pairing
theorem kernel_pairing (E : X → H →L[ℝ] V) (a b x : X) (v w : V) :
    inner ℝ (E x ((E a).adjoint v)) (E x ((E b).adjoint w)) =
      inner ℝ v ((kernel E a x ∘L kernel E x b) w) := by
  simp only [kernel, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Weak scalar Gram reproduction is DERIVED from the actual operator
convolution, including its integrability. -/
-- Review role: MAIN | EvaluationKernelReproduction.sections_gram_of_convolution
theorem sections_gram_of_convolution
    (μ : Measure X) (E : X → H →L[ℝ] V) (a b : X)
    (hint : Integrable (fun x => kernel E a x ∘L kernel E x b) μ)
    (hreturn : (∫ x, kernel E a x ∘L kernel E x b ∂μ) = kernel E a b)
    (v w : V) :
    Integrable (fun x => inner ℝ (E x ((E a).adjoint v)) (E x ((E b).adjoint w))) μ ∧
      (∫ x, inner ℝ (E x ((E a).adjoint v)) (E x ((E b).adjoint w)) ∂μ) =
        inner ℝ ((E a).adjoint v) ((E b).adjoint w) := by
  let L : (V →L[ℝ] V) →L[ℝ] ℝ :=
    (innerSL ℝ v) ∘L (ContinuousLinearMap.apply ℝ V w)
  have he : (fun x => inner ℝ (E x ((E a).adjoint v)) (E x ((E b).adjoint w))) =
      (fun x => L (kernel E a x ∘L kernel E x b)) := by
    funext x
    exact kernel_pairing E a b x v w
  rw [he]
  refine ⟨L.integrable_comp hint, ?_⟩
  rw [L.integral_comp_comm hint, hreturn]
  change inner ℝ v (E a ((E b).adjoint w)) =
    inner ℝ ((E a).adjoint v) ((E b).adjoint w)
  exact (ContinuousLinearMap.adjoint_inner_left (E a) ((E b).adjoint w) v).symm

private def Gram (μ : Measure X) (E : X → H →L[ℝ] V) (u v : H) : Prop :=
  Integrable (fun x => inner ℝ (E x u) (E x v)) μ ∧
    (∫ x, inner ℝ (E x u) (E x v) ∂μ) = inner ℝ u v

omit [CompleteSpace H] [CompleteSpace V] in
private theorem gram_symm {μ : Measure X} {E : X → H →L[ℝ] V} {u v : H}
    (h : Gram μ E u v) : Gram μ E v u := by
  simpa only [Gram, real_inner_comm] using h

omit [CompleteSpace H] [CompleteSpace V] in
private theorem gram_zero_right (μ : Measure X) (E : X → H →L[ℝ] V) (u : H) :
    Gram μ E u 0 := by simp [Gram]

omit [CompleteSpace H] [CompleteSpace V] in
private theorem gram_add_right {μ : Measure X} {E : X → H →L[ℝ] V} {u v w : H}
    (hv : Gram μ E u v) (hw : Gram μ E u w) : Gram μ E u (v+w) := by
  simp only [Gram, map_add, inner_add_right]
  exact ⟨hv.1.add hw.1, by rw [integral_add hv.1 hw.1, hv.2, hw.2]⟩

omit [CompleteSpace H] [CompleteSpace V] in
private theorem gram_smul_right {μ : Measure X} {E : X → H →L[ℝ] V} {u v : H}
    (c : ℝ) (h : Gram μ E u v) : Gram μ E u (c • v) := by
  simp only [Gram, map_smul, inner_smul_right]
  exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

/-- Bilinearity and finite-span induction extend exactly the generator
identities derived above; no all-vector Gram identity is supplied. -/
-- Review role: MAIN | EvaluationKernelReproduction.span_gram_of_convolution
theorem span_gram_of_convolution
    (μ : Measure X) (E : X → H →L[ℝ] V)
    (hint : ∀ a b, Integrable (fun x => kernel E a x ∘L kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, kernel E a x ∘L kernel E x b ∂μ) = kernel E a b)
    {u v : H} (hu : u ∈ generatedSpan E) (hv : v ∈ generatedSpan E) :
    Integrable (fun x => inner ℝ (E x u) (E x v)) μ ∧
      (∫ x, inner ℝ (E x u) (E x v) ∂μ) = inner ℝ u v := by
  have hgen (a : X) (w : V) {z : H} (hz : z ∈ generatedSpan E) :
      Gram μ E ((E a).adjoint w) z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨b, y⟩, rfl⟩ := hz
      exact sections_gram_of_convolution μ E a b (hint a b) (hreturn a b) w y
    | zero => exact gram_zero_right μ E _
    | add z z' _ _ hz hz' => exact gram_add_right hz hz'
    | smul c z _ hz => exact gram_smul_right c hz
  change Gram μ E u v
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, w⟩, rfl⟩ := hu
    exact hgen a w hv
  | zero => exact gram_symm (gram_zero_right μ E v)
  | add u u' _ _ hu hu' => exact gram_symm (gram_add_right (gram_symm hu) (gram_symm hu'))
  | smul c u _ hu => exact gram_symm (gram_smul_right c (gram_symm hu))

/-- Parseval's norm identity on the actual generated algebraic carrier. -/
-- Review role: MAIN | EvaluationKernelReproduction.span_parseval_of_convolution
theorem span_parseval_of_convolution
    (μ : Measure X) (E : X → H →L[ℝ] V)
    (hint : ∀ a b, Integrable (fun x => kernel E a x ∘L kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, kernel E a x ∘L kernel E x b ∂μ) = kernel E a b)
    {u : H} (hu : u ∈ generatedSpan E) :
    Integrable (fun x => ‖E x u‖^2) μ ∧ (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using span_gram_of_convolution μ E hint hreturn hu hu

end Drk.FPL.EvaluationKernelReproduction
