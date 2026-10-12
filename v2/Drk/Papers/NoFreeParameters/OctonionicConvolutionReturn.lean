import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.NoFreeParameters.OctonionicCubicEndpointFiniteObstruction

/-!
The specified full literal octonionic cubic endpoint cannot reproduce under
its own carried-kernel convolution action. The existing action reads the
input's internal kernel and forms its ordered binary octonionic products
under the SAME fixed positive sampling measure. An actual admitted transition
supplies integrability and exact return; neither is an independent hypothesis.

Only the seventeen strictly interior source probes of the existing finite
obstruction are used. The first endpoints allow arbitrary sampling labels in
the full eight-dimensional space. The final endpoints restrict both source
and sampling labels to the strict ball, so no boundary or pole value is used.
The rest of the whole state and its successor remain arbitrary. This excludes
this literal kernel/convolution candidate, without classifying other O kernels
or identifying every reproductive action with convolution.
-/

noncomputable section
namespace Drk.FPL.OctonionicConvolutionReturn

open MeasureTheory Drk.DRK OctonionicBoundaryObstruction
open OctonionicCubicEndpoint (kernel normSq)
open OctonionicCubicEndpointFiniteObstruction (Packet probe probes_inside)

private theorem kernel_nonzero : kernel ≠ 0 := by
  intro h
  have he := congrArg Prod.fst (congrFun (congrFun h 0) 0)
  norm_num [OctonionicCubicEndpoint.kernel_zero_left,
    OctonionicCubicEndpoint.one] at he

variable {Ω State : Type*} [MeasurableSpace Ω]

/-- A direct instance of the existing guarded convolution action. -/
-- Review role: BRIDGE | OctonionicConvolutionReturn.proposal
def proposal (μ : Measure Ω) (label : Ω → Horizontal)
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal (Horizontal → Horizontal → Horizontal) State :=
  CarriedKernelConvolution.proposal kernel kernel_nonzero
    μ label octMul kernelIn extra next

/-- The actual same-kernel transition supplies both analytic inputs to the
seventeen-point obstruction. There is no separate Gram or return premise. -/
-- Review role: MAIN | OctonionicConvolutionReturn.no_transition
theorem no_transition (μ : Measure Ω) (label : Ω → Horizontal)
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (proposal μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    kernel kernel_nonzero μ label octMul kernelIn extra next D h
  exact OctonionicCubicEndpointFiniteObstruction.no_positive_reproducing_measure
    μ label (fun a b => hi (probe a) (probe b))
      (fun a b => congrFun (congrFun hr (probe a)) (probe b))

/-- No reproductive branch exists for this literal convolution candidate,
regardless of the remaining state, successor, measure, or sampling labels. -/
-- Review role: MAIN | OctonionicConvolutionReturn.no_branch
theorem no_branch (μ : Measure Ω) (label : Ω → Horizontal)
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (proposal μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition μ label kernelIn extra next D s t ht

-- Review role: SUPPORT | OctonionicConvolutionReturn.Ball
abbrev Ball := {q : Horizontal // normSq q < 1}

-- Review role: SUPPORT | OctonionicConvolutionReturn.interiorKernel
def interiorKernel (p q : Ball) : Horizontal := kernel p.val q.val

private def interiorProbe (a : Packet) : Ball := ⟨probe a, probes_inside a⟩

private theorem interior_kernel_nonzero : interiorKernel ≠ 0 := by
  intro h
  have he := congrArg Prod.fst
    (congrFun (congrFun h (interiorProbe none)) (interiorProbe none))
  norm_num [interiorKernel, interiorProbe, probe,
    OctonionicCubicEndpoint.kernel_zero_left, OctonionicCubicEndpoint.one] at he

/-- The same existing action with both source and sample types restricted
to the strict ball; the full eight-dimensional value type is unchanged. -/
-- Review role: BRIDGE | OctonionicConvolutionReturn.interiorProposal
def interiorProposal (μ : Measure Ω) (label : Ω → Ball)
    (kernelIn : State → Ball → Ball → Horizontal)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal (Ball → Ball → Horizontal) State :=
  CarriedKernelConvolution.proposal interiorKernel interior_kernel_nonzero
    μ label octMul kernelIn extra next

/-- Strictly interior return alone is already inconsistent. -/
-- Review role: MAIN | OctonionicConvolutionReturn.no_interior_transition
theorem no_interior_transition (μ : Measure Ω) (label : Ω → Ball)
    (kernelIn : State → Ball → Ball → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (interiorProposal μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    interiorKernel interior_kernel_nonzero μ label octMul kernelIn extra next D h
  exact OctonionicCubicEndpointFiniteObstruction.no_positive_reproducing_measure
    μ (fun x => (label x).val)
      (fun a b => hi (interiorProbe a) (interiorProbe b))
      (fun a b => congrFun (congrFun hr (interiorProbe a)) (interiorProbe b))

/-- This endpoint uses no kernel value outside the strict ball. -/
-- Review role: MAIN | OctonionicConvolutionReturn.no_interior_branch
theorem no_interior_branch (μ : Measure Ω) (label : Ω → Ball)
    (kernelIn : State → Ball → Ball → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (interiorProposal μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_interior_transition μ label kernelIn extra next D s t ht

end Drk.FPL.OctonionicConvolutionReturn
