import Drk.Papers.NoFreeParameters.QuaternionicGeneratedEvaluationExclusion

/-!
Only nine evaluation fibers need retain their full values in the compact
quaternionic radial obstruction. The old global equality of nullspaces is
unnecessary: forward inclusion at every label transports the radial relation,
and reverse inclusion at the origin and eight half-axis probes puts the two
calculated sections in the actual generated span.

For evaluators obtained by composing the existing generated evaluation with
real value maps, forward inclusion is automatic. The maps can be singular
away from the nine probes. Neither a scalar diagonal, a global invertible
value frame, nor origin-energy classification is used in this exclusion.
The same feature metric and actual convolution measure are retained.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicFiniteProbeExclusion

open Quaternion MeasureTheory Drk.DRK
open QuaternionicWeightedCubicEvaluation (Carrier evaluation)
open QuaternionicEvaluationRadialObstruction

/-- Origin plus both half-radius points on each of the four real axes. -/
-- Review role: SUPPORT | QuaternionicFiniteProbeExclusion.probe
def probe : Option (Bool × Fin 4) → ℍ
  | none => 0
  | some (sign, a) => (if sign then (1 / 2 : ℝ) else -1 / 2) • axis a

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Adjoint-span membership uses the nullspace equality only at its own
label, not at every label in the chart. -/
-- Review role: BRIDGE | QuaternionicFiniteProbeExclusion.section_mem_generatedSpan_at
theorem section_mem_generatedSpan_at (F : ℍ → Carrier →L[ℝ] V) (q : ℍ)
    (hnull : ∀ f, evaluation q f = 0 ↔ F q f = 0) (v : ℍ) :
    (evaluation q).adjoint v ∈ EvaluationKernelReproduction.generatedSpan F := by
  have hk : (evaluation q).ker = (F q).ker := by
    ext f
    exact hnull f
  have hr : (evaluation q).adjoint.range = (F q).adjoint.range := by
    have hE : (evaluation q).kerᗮ = (evaluation q).adjoint.range := by
      simpa only [Submodule.topologicalClosure_eq_self] using (evaluation q).orthogonal_ker
    have hF : (F q).kerᗮ = (F q).adjoint.range := by
      simpa only [Submodule.topologicalClosure_eq_self] using (F q).orthogonal_ker
    rw [← hE, ← hF, hk]
  obtain ⟨w, hw⟩ : (evaluation q).adjoint v ∈ (F q).adjoint.range := by
    rw [← hr]
    exact ⟨v, rfl⟩
  rw [← hw]
  exact Submodule.subset_span ⟨(q, w), rfl⟩

/-- The actual nine-section calculation supplies both vectors of the
radial contradiction from only nine reverse nullspace implications. -/
-- Review role: MAIN | QuaternionicFiniteProbeExclusion.radial_mem_of_probe_nullspaces
theorem radial_mem_of_probe_nullspaces (F : ℍ → Carrier →L[ℝ] V)
    (hforward : ∀ q f, evaluation q f = 0 → F q f = 0)
    (hback : ∀ a f, F (probe a) f = 0 → evaluation (probe a) f = 0) :
    anchor ∈ EvaluationKernelReproduction.generatedSpan F ∧
      radialSection ∈ EvaluationKernelReproduction.generatedSpan F := by
  have hs (a) (v : ℍ) := section_mem_generatedSpan_at F (probe a)
    (fun f => ⟨hforward _ f, hback a f⟩) v
  have hanchor : anchor ∈ EvaluationKernelReproduction.generatedSpan F := hs none 1
  refine ⟨hanchor, ?_⟩
  apply Submodule.sub_mem
  · apply Submodule.sum_mem
    intro a _
    exact Submodule.add_mem _ (by simpa [probe] using hs (some (true, a)) 1)
      (by simpa [probe] using hs (some (false, a)) 1)
  · exact Submodule.smul_mem _ _ hanchor

/-- The existing radial calculation excludes actual reproduction without
global fiber equality, scalar diagonals, or a classification of the kernel. -/
-- Review role: MAIN | QuaternionicFiniteProbeExclusion.no_operator_reproduction
theorem no_operator_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (F : ℍ → Carrier →L[ℝ] V)
    (hforward : ∀ q f, evaluation q f = 0 → F q f = 0)
    (hback : ∀ a f, F (probe a) f = 0 → evaluation (probe a) f = 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b) μ)
    (hr : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b ∂μ) =
        EvaluationKernelReproduction.kernel F a b) : False := by
  obtain ⟨hu, hw⟩ := radial_mem_of_probe_nullspaces F hforward hback
  exact EvaluationRadialObstruction.no_convolution_of_radial_section μ label F
    anchor radialSection (fun q => 3 * normSq q)
    (fun _ => mul_nonneg (by norm_num) normSq_nonneg)
    (radial_of_nullspace F hforward) radial_orthogonal radial_ne_zero hu hw hi hr

/-- These are the existing generated evaluations in arbitrary real value
maps. No inverse, orthogonality, or complex-line action is built into them. -/
-- Review role: SUPPORT | QuaternionicFiniteProbeExclusion.framedEvaluation
def framedEvaluation (B : ℍ → ℍ →L[ℝ] V) (q : ℍ) : Carrier →L[ℝ] V :=
  B q ∘L evaluation q

/-- Only the nine observed value maps must be injective. -/
-- Review role: MAIN | QuaternionicFiniteProbeExclusion.framed_no_reproduction
theorem framed_no_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (B : ℍ → ℍ →L[ℝ] V) (hB : ∀ a, Function.Injective (B (probe a)))
    (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b, Integrable (fun x =>
      EvaluationKernelReproduction.kernel (framedEvaluation B) a (label x) ∘L
        EvaluationKernelReproduction.kernel (framedEvaluation B) (label x) b) μ)
    (hr : ∀ a b, (∫ x,
      EvaluationKernelReproduction.kernel (framedEvaluation B) a (label x) ∘L
        EvaluationKernelReproduction.kernel (framedEvaluation B) (label x) b ∂μ) =
          EvaluationKernelReproduction.kernel (framedEvaluation B) a b) : False := by
  apply no_operator_reproduction (framedEvaluation B) _ _ μ label hi hr
  · intro q f hf
    simp [framedEvaluation, hf]
  · intro a f hf
    exact (hB a) (hf.trans (map_zero (B (probe a))).symm)

/-- Nonzero carriage follows from the retained origin evaluation, rather
than a separately supplied nonzero-kernel premise. -/
-- Review role: MAIN | QuaternionicFiniteProbeExclusion.framed_kernel_nonzero
theorem framed_kernel_nonzero
    (B : ℍ → ℍ →L[ℝ] V) (hB : ∀ a, Function.Injective (B (probe a))) :
    EvaluationKernelReproduction.kernel (framedEvaluation B) ≠ 0 := by
  intro hK
  let F := framedEvaluation B
  have hzero (v : V) : F 0 ((F 0).adjoint v) = 0 :=
    congrArg (fun K : ℍ → ℍ → (V →L[ℝ] V) => K 0 0 v) hK
  have hadj (v : V) : (F 0).adjoint v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [ContinuousLinearMap.adjoint_inner_left, hzero, inner_zero_right]
  have hf (f : Carrier) : F 0 f = 0 := by
    apply ext_inner_left ℝ
    intro v
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, inner_zero_left, inner_zero_right]
  have hb : B 0 1 = 0 := by
    simpa [F, framedEvaluation, anchor_evaluation] using hf anchor
  exact one_ne_zero ((hB none) (hb.trans (map_zero (B 0)).symm))

/-- The predecessor clause supplies the integral and exact-return inputs.
The old global value-frame and nullspace conditions are absent. -/
-- Review role: MAIN | QuaternionicFiniteProbeExclusion.framed_admitted_empty
theorem framed_admitted_empty {Ω State : Type*} [MeasurableSpace Ω]
    (B : ℍ → ℍ →L[ℝ] V) (hB : ∀ a, Function.Injective (B (probe a)))
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (V →L[ℝ] V)) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal
      (EvaluationKernelReproduction.kernel (framedEvaluation B)) (framed_kernel_nonzero B hB)
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition _ _
    μ label (fun A B => A ∘L B) kernelIn extra next D (s := p) (t := s) ⟨hp, hout, hs⟩
  exact framed_no_reproduction B hB μ label hi (fun a b => congrFun (congrFun hr a) b)

end Drk.FPL.QuaternionicFiniteProbeExclusion
