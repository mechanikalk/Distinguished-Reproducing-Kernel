import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.NoFreeParameters.OctonionicWeightedCubicMeasure

/-!
Compact octonionic norm-cubic exclusion used by the paper.
The carried-kernel action evaluates ordered binary products under the same
positive measure. Its three-probe calculation excludes exact reproduction
with arbitrary full-carrier samples, hence excludes prior admission.

The inverse seventeen-probe branch is omitted from this paper copy; all
retained definitions, theorem statements, and proof bodies are unchanged.
-/

noncomputable section
namespace Drk.FPL.OctonionicConvolutionReturn

open MeasureTheory Drk.DRK OctonionicBoundaryObstruction

variable {Ω State : Type*} [MeasurableSpace Ω]

private theorem compact_kernel_nonzero : OctonionicWeightedCubicMeasure.kernel ≠ 0 := by
  intro h
  have he := congrArg Prod.fst (congrFun (congrFun h 0) 0)
  norm_num [OctonionicWeightedCubicMeasure.kernel_zero_left] at he

/-- The compact norm-weighted cubic is evaluated by the same ordered,
integrability-guarded carried-kernel construction. -/
-- Review role: BRIDGE | OctonionicConvolutionReturn.compactProposal
def compactProposal (μ : Measure Ω) (label : Ω → Horizontal)
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal (Horizontal → Horizontal → Horizontal) State :=
  CarriedKernelConvolution.proposal OctonionicWeightedCubicMeasure.kernel
    compact_kernel_nonzero μ label octMul kernelIn extra next

/-- Actual admission supplies both analytic inputs of the three-probe compact
obstruction. Normalization, positivity and support restrictions are not
independent hypotheses. -/
-- Review role: MAIN | OctonionicConvolutionReturn.no_compact_transition
theorem no_compact_transition (μ : Measure Ω) (label : Ω → Horizontal)
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (compactProposal μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    OctonionicWeightedCubicMeasure.kernel compact_kernel_nonzero
      μ label octMul kernelIn extra next D h
  exact OctonionicWeightedCubicMeasure.no_positive_reproducing_measure μ label
    (fun a b => hi (OctonionicWeightedCubicMeasure.probe a)
      (OctonionicWeightedCubicMeasure.probe b))
    (fun a b => congrFun (congrFun hr (OctonionicWeightedCubicMeasure.probe a))
      (OctonionicWeightedCubicMeasure.probe b))

/-- Prior production would give a forbidden compact transition, so even one
admitted state is impossible for this construction. -/
-- Review role: MAIN | OctonionicConvolutionReturn.compact_admitted_empty
theorem compact_admitted_empty (μ : Measure Ω) (label : Ω → Horizontal)
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (compactProposal μ label kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact no_compact_transition μ label kernelIn extra next D p s ⟨hp, hout, hs⟩

end Drk.FPL.OctonionicConvolutionReturn
