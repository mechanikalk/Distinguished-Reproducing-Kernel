import Drk.Papers.NoFreeParameters.CompactKernelParseval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
The SAME point evaluations extend generated Parseval to the whole separated
section carrier under an arbitrary measure. Fatou supplies a contraction;
the triangle inequality on scalar norm functions supplies the reverse bound.
No compactness, finite measure, uniform evaluation bound or finite dimension
is required. Scalar energy measurability is enough for this identity.

An actual value-valued L2 realization additionally needs strong measurability
of the adjoint sections. This is explicit: scalar Gram integrability alone
does not imply it. Density extends that measurability, and the constructed
linear isometry is represented almost everywhere by the SAME E_x u.
No candidate's kernel, measure, value action or primitive response is selected.
-/

noncomputable section
namespace Drk.FPL.GeneratedEvaluationLpExtension
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X H V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
private theorem norm_measurable {μ : Measure X} {f : X → V}
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    AEStronglyMeasurable (fun x => ‖f x‖) μ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable

private theorem scalar_toLp_sq {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, sq_abs]

private theorem source_eLpNorm {μ : Measure X} {E : X → H →L[ℝ] V} {u : H}
    (hi : Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hp : (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2) :
    eLpNorm (fun x => ‖E x u‖) 2 μ = ENNReal.ofReal ‖u‖ := by
  have hm := norm_measurable hi
  have hl : MemLp (fun x => ‖E x u‖) 2 μ :=
    (memLp_two_iff_integrable_sq hm).mpr hi
  have hs := scalar_toLp_sq hl
  rw [hp] at hs
  have hn : ‖hl.toLp (fun x => ‖E x u‖)‖ = ‖u‖ := by
    nlinarith [norm_nonneg (hl.toLp (fun x => ‖E x u‖)), norm_nonneg u]
  rw [← Lp.enorm_toLp hl, ← ofReal_norm_eq_enorm, hn]

private theorem closure_contraction (μ : Measure X) (E : X → H →L[ℝ] V)
    (S : Submodule ℝ H)
    (hi : ∀ u ∈ S, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hp : ∀ u ∈ S, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    {u : H} (hu : u ∈ closure (S : Set H)) :
    MemLp (fun x => ‖E x u‖) 2 μ ∧
      eLpNorm (fun x => ‖E x u‖) 2 μ ≤ ENNReal.ofReal ‖u‖ := by
  obtain ⟨s, hsS, hs⟩ := mem_closure_iff_seq_limit.mp hu
  have hm (n : ℕ) := norm_measurable (hi (s n) (hsS n))
  have ht (x : X) : Tendsto (fun n => ‖E x (s n)‖) atTop (𝓝 ‖E x u‖) :=
    (((E x).continuous.tendsto u).comp hs).norm
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) hm
    (fun x => ‖E x u‖) (Eventually.of_forall ht)
  have hnorm : (fun n => eLpNorm (fun x => ‖E x (s n)‖) 2 μ) =
      (fun n => ENNReal.ofReal ‖s n‖) := by
    funext n
    exact source_eLpNorm (hi (s n) (hsS n)) (hp (s n) (hsS n))
  have hsn : Tendsto (fun n => ENNReal.ofReal ‖s n‖) atTop
      (𝓝 (ENNReal.ofReal ‖u‖)) := ENNReal.continuous_ofReal.tendsto _ |>.comp hs.norm
  rw [hnorm, hsn.liminf_eq] at hlim
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hm (Eventually.of_forall ht),
    hlim.trans_lt ENNReal.ofReal_lt_top⟩, hlim⟩

/-- Dense linear difference control extends scalar Parseval on any measure.
The value-valued evaluations need not yet be strongly measurable. -/
-- Review role: MAIN | GeneratedEvaluationLpExtension.parseval_of_dense_submodule
theorem parseval_of_dense_submodule (μ : Measure X) (E : X → H →L[ℝ] V)
    (S : Submodule ℝ H) (hdense : Dense (S : Set H))
    (hi : ∀ u ∈ S, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hp : ∀ u ∈ S, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2) (u : H) :
    Integrable (fun x => ‖E x u‖ ^ 2) μ ∧
      (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  have hc (v : H) := closure_contraction μ E S hi hp (hdense v)
  obtain ⟨s, hsS, hs⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  have hreverse (n : ℕ) : ENNReal.ofReal ‖s n‖ ≤
      eLpNorm (fun x => ‖E x u‖) 2 μ + ENNReal.ofReal ‖s n - u‖ := by
    rw [← source_eLpNorm (hi (s n) (hsS n)) (hp (s n) (hsS n))]
    calc
      _ ≤ eLpNorm ((fun x => ‖E x u‖) + (fun x => ‖E x (s n - u)‖)) 2 μ := by
        apply eLpNorm_mono_real
        intro x
        simp only [norm_norm, Pi.add_apply, map_sub]
        calc
          ‖E x (s n)‖ = ‖E x u + (E x (s n) - E x u)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      _ ≤ eLpNorm (fun x => ‖E x u‖) 2 μ +
          eLpNorm (fun x => ‖E x (s n - u)‖) 2 μ :=
        eLpNorm_add_le (hc u).1.1 (hc (s n - u)).1.1 (by norm_num)
      _ ≤ _ := add_le_add le_rfl (hc (s n - u)).2
  have htleft : Tendsto (fun n => ENNReal.ofReal ‖s n‖) atTop
      (𝓝 (ENNReal.ofReal ‖u‖)) := ENNReal.continuous_ofReal.tendsto _ |>.comp hs.norm
  have htright : Tendsto (fun n => eLpNorm (fun x => ‖E x u‖) 2 μ +
      ENNReal.ofReal ‖s n - u‖) atTop (𝓝 (eLpNorm (fun x => ‖E x u‖) 2 μ)) := by
    have hsub : Tendsto (fun n => ‖s n - u‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using (hs.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))).norm
    have ht := ENNReal.continuous_ofReal.tendsto 0 |>.comp hsub
    simpa using tendsto_const_nhds.add ht
  have he : eLpNorm (fun x => ‖E x u‖) 2 μ = ENNReal.ofReal ‖u‖ :=
    le_antisymm (hc u).2 (le_of_tendsto_of_tendsto htleft htright (Eventually.of_forall hreverse))
  refine ⟨(hc u).1.integrable_sq, ?_⟩
  rw [← scalar_toLp_sq (hc u).1, Lp.norm_toLp, he, ENNReal.toReal_ofReal (norm_nonneg u)]

section Hilbert
variable [CompleteSpace H] [CompleteSpace V]

/-- Literal reproduction of the maintained evaluation kernel supplies full
Parseval directly; no compactness, detecting diagonal or finite measure. -/
-- Review role: MAIN | GeneratedEvaluationLpExtension.parseval_of_convolution
theorem parseval_of_convolution (μ : Measure X) (E : X → H →L[ℝ] V)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (hint : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
        EvaluationKernelReproduction.kernel E a b) (u : H) :
    Integrable (fun x => ‖E x u‖ ^ 2) μ ∧
      (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 :=
  parseval_of_dense_submodule μ E (EvaluationKernelReproduction.generatedSpan E)
    (CompactKernelParseval.adjoint_sections_dense E hseparate)
    (fun _ hu => (EvaluationKernelReproduction.span_parseval_of_convolution
      μ E hint hreturn hu).1)
    (fun _ hu => (EvaluationKernelReproduction.span_parseval_of_convolution
      μ E hint hreturn hu).2) u

/-- Strong measurability is supplied only on literal adjoint sections, then
derived for every actual section by finite linearity and pointwise limits. -/
-- Review role: MAIN | GeneratedEvaluationLpExtension.aestronglyMeasurable_of_adjoint_sections
theorem aestronglyMeasurable_of_adjoint_sections (μ : Measure X)
    (E : X → H →L[ℝ] V)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (hmeas : ∀ a v, AEStronglyMeasurable (fun x => E x ((E a).adjoint v)) μ)
    (u : H) : AEStronglyMeasurable (fun x => E x u) μ := by
  have hm : ∀ v ∈ EvaluationKernelReproduction.generatedSpan E,
      AEStronglyMeasurable (fun x => E x v) μ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨a,w⟩, rfl⟩ := hv
      exact hmeas a w
    | zero => simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (0 : V)) μ)
    | add v w _ _ hv hw => simpa only [map_add] using hv.add hw
    | smul c v _ hv => simpa only [map_smul] using hv.const_smul c
  obtain ⟨s, hsS, hs⟩ := mem_closure_iff_seq_limit.mp
    (CompactKernelParseval.adjoint_sections_dense E hseparate u)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => hm (s n) (hsS n))
    (Eventually.of_forall (fun x => ((E x).continuous.tendsto u).comp hs))

variable (μ : Measure X) (E : X → H →L[ℝ] V)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (hint : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b) μ)
    (hreturn : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel E a x ∘L
      EvaluationKernelReproduction.kernel E x b ∂μ) =
        EvaluationKernelReproduction.kernel E a b)
    (hmeas : ∀ a v, AEStronglyMeasurable (fun x => E x ((E a).adjoint v)) μ)

include hseparate hint hreturn hmeas in
/-- Each full value-valued evaluation function lies in the SAME measure's L2.
No strong measurability is inferred merely from scalar Gram products. -/
-- Review role: BRIDGE | GeneratedEvaluationLpExtension.evaluation_memLp
theorem evaluation_memLp (u : H) : MemLp (fun x => E x u) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_of_adjoint_sections μ E hseparate hmeas u)).mpr
    (parseval_of_convolution μ E hseparate hint hreturn u).1

omit [CompleteSpace V] in
private theorem value_toLp_sq {f : X → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx]

/-- Construct the actual evaluation realization; its norm is derived from
literal convolution. Its output is the equivalence class of x ↦ E_x u. -/
-- Review role: SUPPORT | GeneratedEvaluationLpExtension.evaluationIsometry
def evaluationIsometry : H →ₗᵢ[ℝ] Lp V 2 μ where
  toFun u := (evaluation_memLp μ E hseparate hint hreturn hmeas u).toLp (fun x => E x u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(evaluation_memLp μ E hseparate hint hreturn hmeas (u+v)).coeFn_toLp,
      (evaluation_memLp μ E hseparate hint hreturn hmeas u).coeFn_toLp,
      (evaluation_memLp μ E hseparate hint hreturn hmeas v).coeFn_toLp,
      Lp.coeFn_add
        ((evaluation_memLp μ E hseparate hint hreturn hmeas u).toLp (fun x => E x u))
        ((evaluation_memLp μ E hseparate hint hreturn hmeas v).toLp (fun x => E x v))]
      with x hsum hu hv hadd
    calc
      _ = E x (u + v) := hsum
      _ = E x u + E x v := (E x).map_add u v
      _ = _ := by simpa only [Pi.add_apply, hu, hv] using hadd.symm
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(evaluation_memLp μ E hseparate hint hreturn hmeas (c • u)).coeFn_toLp,
      (evaluation_memLp μ E hseparate hint hreturn hmeas u).coeFn_toLp,
      Lp.coeFn_smul c
        ((evaluation_memLp μ E hseparate hint hreturn hmeas u).toLp (fun x => E x u))]
      with x hsmul hu hscalar
    calc
      _ = E x (c • u) := hsmul
      _ = c • E x u := (E x).map_smul c u
      _ = _ := by simpa only [Pi.smul_apply, hu] using hscalar.symm
  norm_map' u := by
    change ‖(evaluation_memLp μ E hseparate hint hreturn hmeas u).toLp
      (fun x => E x u)‖ = ‖u‖
    have hs := value_toLp_sq μ (evaluation_memLp μ E hseparate hint hreturn hmeas u)
    rw [(parseval_of_convolution μ E hseparate hint hreturn u).2] at hs
    nlinarith [norm_nonneg u,
      norm_nonneg ((evaluation_memLp μ E hseparate hint hreturn hmeas u).toLp (fun x => E x u))]

/-- The constructed realization is the original pointwise evaluator almost
everywhere, on the whole carrier and all value components. -/
-- Review role: MAIN | GeneratedEvaluationLpExtension.evaluationIsometry_ae
theorem evaluationIsometry_ae (u : H) :
    evaluationIsometry μ E hseparate hint hreturn hmeas u =ᵐ[μ] (fun x => E x u) :=
  (evaluation_memLp μ E hseparate hint hreturn hmeas u).coeFn_toLp

/-- Every convergent finite-section presentation has this actual L2 limit,
whose almost-everywhere representative is the original evaluated section.
No derivative or integral is interchanged with the presentation limit. -/
-- Review role: MAIN | GeneratedEvaluationLpExtension.evaluationIsometry_realizes_limits
theorem evaluationIsometry_realizes_limits (s : ℕ → H) (u : H)
    (hs : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun n => evaluationIsometry μ E hseparate hint hreturn hmeas (s n)) atTop
      (𝓝 (evaluationIsometry μ E hseparate hint hreturn hmeas u)) ∧
    evaluationIsometry μ E hseparate hint hreturn hmeas u =ᵐ[μ] (fun x => E x u) :=
  ⟨((evaluationIsometry μ E hseparate hint hreturn hmeas).continuous.tendsto u).comp hs,
    evaluationIsometry_ae μ E hseparate hint hreturn hmeas u⟩

end Hilbert
end Drk.FPL.GeneratedEvaluationLpExtension
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
