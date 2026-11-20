import Drk.Papers.NoFreeParameters.QuaternionicFiniteProbeExclusion

noncomputable section
open Quaternion MeasureTheory Drk.DRK Drk.FPL
open QuaternionicFiniteProbeExclusion

#print axioms section_mem_generatedSpan_at
#print axioms radial_mem_of_probe_nullspaces
#print axioms no_operator_reproduction
#print axioms framed_no_reproduction
#print axioms framed_kernel_nonzero
#print axioms framed_admitted_empty

-- A smooth value map singular on the entire unit sphere: the old globally
-- invertible-value-frame theorem does not apply to this evaluator.
private def singularFrame (q : ℍ) : ℍ →L[ℝ] ℍ :=
  (normSq q - 1) • ContinuousLinearMap.id ℝ ℍ

private theorem probe_weight_nonzero (a : Option (Bool × Fin 4)) :
    normSq (probe a) - 1 ≠ 0 := by
  rcases a with _ | ⟨sign, a⟩
  · norm_num [probe]
  · cases sign <;> fin_cases a <;>
      norm_num [probe, QuaternionicEvaluationRadialObstruction.axis, normSq_def']

private theorem singularFrame_probes (a : Option (Bool × Fin 4)) :
    Function.Injective (singularFrame (probe a)) := by
  intro x y h
  exact smul_right_injective _ (probe_weight_nonzero a) h

example : ¬ Function.Injective (singularFrame 1) := by
  intro h
  have he : singularFrame 1 0 = singularFrame 1 1 := by simp [singularFrame]
  exact zero_ne_one (h he)

-- This strictly weaker finite-probe endpoint still excludes the actual
-- same-measure convolution, with its nonzero kernel computed internally.
example {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → (ℍ →L[ℝ] ℍ)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal
      (EvaluationKernelReproduction.kernel (framedEvaluation singularFrame))
      (framed_kernel_nonzero singularFrame singularFrame_probes)
      μ label (fun U V => U ∘L V) inputK extra next).AdmittedDomain) (s : S) :
    ¬ D.admitted s :=
  framed_admitted_empty singularFrame singularFrame_probes μ label inputK extra next D s
