import Drk.Papers.NoFreeParameters.QuaternionicEvaluationConvolution

/-!
A radial section obstruction using the SAME real feature metric and sampling
measure. Eight half-axis sections and the origin section produce a nonzero
vector orthogonal to the origin section whose evaluated value is a nonnegative
radial multiple of that section. Actual operator convolution supplies both
mixed Gram reproduction and Parseval on their generated span.

Equal evaluation nullspaces alone transport the radial relation and generated
span. No cubic diagonal, scalar coisometry, quaternionic value linearity,
orthogonal value frame, or formula identifying the new kernel is assumed.
The evaluation nullspaces on the specified feature carrier remain an explicit
coverage input; they are not derived here from an arbitrary full DRK datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationRadialObstruction
open MeasureTheory

variable {X Ω H V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The original finite-span convolution calculation with arbitrary sample
labels. The measure does not need to live on the source-label space. -/
-- Review role: MAIN | EvaluationRadialObstruction.sampled_span_gram
 theorem sampled_span_gram
    (μ : Measure Ω) (label : Ω → X) (F : X → H →L[ℝ] V)
    (hi : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b) μ)
    (hr : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b ∂μ) =
        EvaluationKernelReproduction.kernel F a b)
    {u v : H} (hu : u ∈ EvaluationKernelReproduction.generatedSpan F)
    (hv : v ∈ EvaluationKernelReproduction.generatedSpan F) :
    Integrable (fun x => inner ℝ (F (label x) u) (F (label x) v)) μ ∧
      (∫ x, inner ℝ (F (label x) u) (F (label x) v) ∂μ) = inner ℝ u v := by
  let G (u v : H) : Prop :=
    Integrable (fun x => inner ℝ (F (label x) u) (F (label x) v)) μ ∧
      (∫ x, inner ℝ (F (label x) u) (F (label x) v) ∂μ) = inner ℝ u v
  have hsymm {u v : H} (h : G u v) : G v u := by
    simpa only [G, real_inner_comm] using h
  have hzero (u : H) : G u 0 := by simp [G]
  have hadd {u v w : H} (hv : G u v) (hw : G u w) : G u (v+w) := by
    simp only [G, map_add, inner_add_right]
    exact ⟨hv.1.add hw.1, by rw [integral_add hv.1 hw.1, hv.2, hw.2]⟩
  have hsmul {u v : H} (c : ℝ) (h : G u v) : G u (c • v) := by
    simp only [G, map_smul, inner_smul_right]
    exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
  have hpair (a b : X) (v w : V) : G ((F a).adjoint v) ((F b).adjoint w) := by
    let L : (V →L[ℝ] V) →L[ℝ] ℝ :=
      (innerSL ℝ v) ∘L (ContinuousLinearMap.apply ℝ V w)
    have he (x : Ω) : inner ℝ (F (label x) ((F a).adjoint v))
        (F (label x) ((F b).adjoint w)) =
        L (EvaluationKernelReproduction.kernel F a (label x) ∘L
          EvaluationKernelReproduction.kernel F (label x) b) :=
      EvaluationKernelReproduction.kernel_pairing F a b (label x) v w
    change Integrable _ μ ∧ _ = _
    simp_rw [he]
    refine ⟨L.integrable_comp (hi a b), ?_⟩
    rw [L.integral_comp_comm (hi a b), hr]
    exact (ContinuousLinearMap.adjoint_inner_left (F a) ((F b).adjoint w) v).symm
  have hgen (a : X) (w : V) {z : H}
      (hz : z ∈ EvaluationKernelReproduction.generatedSpan F) : G ((F a).adjoint w) z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨b, y⟩, rfl⟩ := hz
      exact hpair a b w y
    | zero => exact hzero _
    | add z z' _ _ hz hz' => exact hadd hz hz'
    | smul c z _ hz => exact hsmul c hz
  change G u v
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, w⟩, rfl⟩ := hu
    exact hgen a w hv
  | zero => exact hsymm (hzero v)
  | add u u' _ _ hu hu' => exact hsymm (hadd (hsymm hu) (hsymm hu'))
  | smul c u _ hu => exact hsymm (hsmul c (hsymm hu))

omit [CompleteSpace H] [CompleteSpace V] in
/-- A nonzero section orthogonal to another cannot evaluate everywhere as
a nonnegative multiple of it under exact mixed Gram and norm reproduction.
This is an evaluated two-vector criterion on arbitrary real Hilbert spaces. -/
-- Review role: MAIN | EvaluationRadialObstruction.no_reproduction_of_radial_section
theorem no_reproduction_of_radial_section
    (μ : Measure Ω) (F : Ω → H →L[ℝ] V) (u w : H) (c : Ω → ℝ)
    (hc : ∀ x, 0 ≤ c x) (hrel : ∀ x, F x w = c x • F x u)
    (horth : inner ℝ u w = 0) (hw : w ≠ 0)
    (hi : Integrable (fun x => inner ℝ (F x u) (F x w)) μ)
    (hmixed : (∫ x, inner ℝ (F x u) (F x w) ∂μ) = inner ℝ u w)
    (hnorm : (∫ x, ‖F x w‖^2 ∂μ) = ‖w‖^2) : False := by
  have hinner (x : Ω) : inner ℝ (F x u) (F x w) = c x * ‖F x u‖^2 := by
    rw [hrel, inner_smul_right, real_inner_self_eq_norm_sq]
  have hzero : ∀ᵐ x ∂μ, F x w = 0 := by
    have he : (∫ x, inner ℝ (F x u) (F x w) ∂μ) = 0 := hmixed.trans horth
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun x => by rw [hinner]; exact mul_nonneg (hc x) (sq_nonneg _)) hi).mp he
    filter_upwards [hz] with x hx
    rw [hinner] at hx
    rw [hrel]
    rcases mul_eq_zero.mp hx with hc0 | hu0
    · simp [hc0]
    · have hu : F x u = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hu0)
      simp [hu]
  have hnorm0 : (∫ x, ‖F x w‖^2 ∂μ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [hzero] with x hx
        simp [hx])
      _ = 0 := integral_zero _ _
  exact hw (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (hnorm.symm.trans hnorm0)))

/-- The actual convolution, rather than an independently supplied Parseval
pairing, supplies both identities used by the radial criterion. -/
-- Review role: MAIN | EvaluationRadialObstruction.no_convolution_of_radial_section
theorem no_convolution_of_radial_section
    (μ : Measure Ω) (label : Ω → X) (F : X → H →L[ℝ] V)
    (u w : H) (c : X → ℝ) (hc : ∀ q, 0 ≤ c q)
    (hrel : ∀ q, F q w = c q • F q u)
    (horth : inner ℝ u w = 0) (hw : w ≠ 0)
    (hu : u ∈ EvaluationKernelReproduction.generatedSpan F)
    (hws : w ∈ EvaluationKernelReproduction.generatedSpan F)
    (hi : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b) μ)
    (hr : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b ∂μ) =
        EvaluationKernelReproduction.kernel F a b) : False := by
  have huv := sampled_span_gram μ label F hi hr hu hws
  have hww := sampled_span_gram μ label F hi hr hws hws
  apply no_reproduction_of_radial_section μ (fun x => F (label x)) u w
    (fun x => c (label x)) (fun x => hc (label x)) (fun x => hrel (label x))
    horth hw huv.1 huv.2
  simpa only [real_inner_self_eq_norm_sq] using hww.2

end Drk.FPL.EvaluationRadialObstruction

namespace Drk.FPL.QuaternionicEvaluationRadialObstruction
open Quaternion MeasureTheory Drk.DRK
open QuaternionicWeightedCubicEvaluation (Carrier evaluation)
open QuaternionicWeightedCubicAudit (kernel)

/-- Four full quaternionic axes; none is selected as a scalar plane. -/
-- Review role: SUPPORT | QuaternionicEvaluationRadialObstruction.axis
def axis : Fin 4 → ℍ := ![1, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

-- Review role: SUPPORT | QuaternionicEvaluationRadialObstruction.anchor
def anchor : Carrier := (evaluation 0).adjoint 1

/-- An actual finite sum of nine adjoint evaluation sections. -/
-- Review role: SUPPORT | QuaternionicEvaluationRadialObstruction.radialSection
def radialSection : Carrier :=
  (∑ a : Fin 4, ((evaluation ((1/2 : ℝ) • axis a)).adjoint 1 +
    (evaluation ((-1/2 : ℝ) • axis a)).adjoint 1)) - (8 : ℝ) • anchor

-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.anchor_evaluation
theorem anchor_evaluation (q : ℍ) : evaluation q anchor = 1 := by
  rw [anchor, QuaternionicWeightedCubicEvaluation.evaluation_contraction,
    QuaternionicWeightedCubicAudit.kernel_zero_right, one_mul]

/-- Averaging all four quaternionic axes cancels the entire nonreal part,
leaving a positive radial multiplier in the full value fiber. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.radial_evaluation
theorem radial_evaluation (q : ℍ) :
    evaluation q radialSection = ((3 * normSq q : ℝ) : ℍ) := by
  simp only [radialSection, map_sub, map_sum, map_add, map_smul,
    QuaternionicWeightedCubicEvaluation.evaluation_contraction, mul_one, anchor_evaluation]
  ext <;> norm_num [axis, kernel, Fin.sum_univ_succ, normSq_def', pow_two] <;> ring

/-- Orthogonality is measured in the original fixed feature metric. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.radial_orthogonal
theorem radial_orthogonal : inner ℝ anchor radialSection = 0 := by
  rw [anchor, ContinuousLinearMap.adjoint_inner_left, radial_evaluation]
  simp

-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.radial_ne_zero
theorem radial_ne_zero : radialSection ≠ 0 := by
  intro h
  have he := radial_evaluation (1 : ℍ)
  rw [h, map_zero] at he
  have hr := congrArg (fun q : ℍ => q.re) he
  norm_num at hr

/-- Nullspace inclusion already transports the one actual radial relation;
no value-side metric or normalization is needed. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.radial_of_nullspace
 theorem radial_of_nullspace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 → F q v = 0) (q : ℍ) :
    F q radialSection = (3 * normSq q) • F q anchor := by
  have he : evaluation q (radialSection - (3 * normSq q) • anchor) = 0 := by
    rw [map_sub, map_smul, radial_evaluation, anchor_evaluation]
    rw [← Quaternion.coe_mul_eq_smul, mul_one, sub_self]
  have hf := hnull q _ he
  rw [map_sub, map_smul, sub_eq_zero] at hf
  exact hf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- On the same finite feature carrier, equal evaluation nullspaces identify
the adjoint ranges. The value maps themselves can have any positive metric. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.section_mem_generatedSpan
 theorem section_mem_generatedSpan (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 ↔ F q v = 0) (q : ℍ) (v : ℍ) :
    (evaluation q).adjoint v ∈ EvaluationKernelReproduction.generatedSpan F := by
  have hk : (evaluation q).ker = (F q).ker := by
    ext z
    exact hnull q z
  have hr : (evaluation q).adjoint.range = (F q).adjoint.range := by
    have hE : (evaluation q).kerᗮ = (evaluation q).adjoint.range := by
      simpa only [Submodule.topologicalClosure_eq_self] using (evaluation q).orthogonal_ker
    have hF : (F q).kerᗮ = (F q).adjoint.range := by
      simpa only [Submodule.topologicalClosure_eq_self] using (F q).orthogonal_ker
    rw [← hE, ← hF, hk]
  have hm : (evaluation q).adjoint v ∈ (F q).adjoint.range := by
    rw [← hr]
    exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := hm
  rw [← hw]
  exact Submodule.subset_span ⟨(q,w), rfl⟩

/-- The two calculated sections belong to the actual new evaluator's span,
without postulating their adjoint formulas for that evaluator. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.radial_mem_generatedSpan
theorem radial_mem_generatedSpan (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 ↔ F q v = 0) :
    anchor ∈ EvaluationKernelReproduction.generatedSpan F ∧
      radialSection ∈ EvaluationKernelReproduction.generatedSpan F := by
  have hs := section_mem_generatedSpan F hnull
  refine ⟨hs 0 1, ?_⟩
  apply Submodule.sub_mem
  · exact Submodule.sum_mem _ (fun a _ => Submodule.add_mem _ (hs _ _) (hs _ _))
  · exact Submodule.smul_mem _ _ (hs 0 1)

/-- Equal evaluation nullspaces suffice; the earlier cubic-diagonal and
scalar-coisometry hypotheses have been removed. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.no_operator_reproduction
 theorem no_operator_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 ↔ F q v = 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b) μ)
    (hr : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b ∂μ) =
        EvaluationKernelReproduction.kernel F a b) : False := by
  obtain ⟨hu, hw⟩ := radial_mem_generatedSpan F hnull
  exact EvaluationRadialObstruction.no_convolution_of_radial_section μ label F
    anchor radialSection (fun q => 3 * normSq q)
    (fun q => mul_nonneg (by norm_num) Quaternion.normSq_nonneg)
    (radial_of_nullspace F (fun q v h => (hnull q v).mp h))
    radial_orthogonal radial_ne_zero hu hw hi hr

/-- The guarded SAME-kernel action supplies every analytic input to this
exclusion. Other state content and its prescribed successor are arbitrary. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.no_transition
theorem no_transition {Ω State : Type*} [MeasurableSpace Ω]
    (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 ↔ F q v = 0)
    (hK : EvaluationKernelReproduction.kernel F ≠ 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (V →L[ℝ] V)) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F) hK
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    (EvaluationKernelReproduction.kernel F) hK μ label (fun A B => A ∘L B)
    kernelIn extra next D h
  exact no_operator_reproduction F hnull μ label hi
    (fun a b => congrFun (congrFun hr a) b)

/-- Prior production excludes every admitted state for this enlarged family
of evaluators, using no new admission condition. -/
-- Review role: MAIN | QuaternionicEvaluationRadialObstruction.admitted_empty
theorem admitted_empty {Ω State : Type*} [MeasurableSpace Ω]
    (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 ↔ F q v = 0)
    (hK : EvaluationKernelReproduction.kernel F ≠ 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (V →L[ℝ] V)) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F) hK
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact no_transition F hnull hK μ label kernelIn extra next D p s ⟨hp, hout, hs⟩

end Drk.FPL.QuaternionicEvaluationRadialObstruction
