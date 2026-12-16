import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.NoFreeParameters.QuaternionicCoordinateRestriction

/-!
The literal compact norm-cubic quaternionic kernel cannot have a reproductive
branch of its own carried-kernel convolution action. The action reads the
input's internal kernel and calculates full ordered quaternionic products
under the same fixed positive sampling measure. A transition supplies both
integrability and reproduction; neither is an extra premise of the exclusion.

The sampling labels retain all ambient coordinates, and the remaining state
can evolve arbitrarily. This excludes the specified kernel/action family;
it does not identify the kernel or integral action of every H realization.
-/

noncomputable section
namespace Drk.FPL.QuaternionicConvolutionReturn

open Quaternion MeasureTheory Drk.DRK
open QuaternionicCoordinateRestriction

variable {ι Ω State : Type*} [Fintype ι] [MeasurableSpace Ω]

-- Review role: SUPPORT | QuaternionicConvolutionReturn.compact_kernel_nonzero
theorem compact_kernel_nonzero :
    (compactKernel : (ι → ℍ) → (ι → ℍ) → ℍ) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  norm_num [compactKernel] at h0

/-- The actual output is the full quaternionic convolution of the input kernel. -/
-- Review role: BRIDGE | QuaternionicConvolutionReturn.proposal
def proposal (μ : Measure Ω) (label : Ω → ι → ℍ)
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal ((ι → ℍ) → (ι → ℍ) → ℍ) State :=
  CarriedKernelConvolution.proposal compactKernel compact_kernel_nonzero
    μ label (fun a b => a * b) kernelIn extra next

variable [Nonempty ι] (μ : Measure Ω) (label : Ω → ι → ℍ)
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (next : State → State)

/-- One actual transition already contradicts the same-kernel integral test. -/
-- Review role: MAIN | QuaternionicConvolutionReturn.no_transition
theorem no_transition (D : (proposal μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  classical
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    compactKernel compact_kernel_nonzero μ label (fun a b => a * b)
    kernelIn extra next D h
  apply no_compact_affine_reproduction μ label (Classical.choice ‹Nonempty ι›) hi
  intro p q
  exact congrFun (congrFun hr p) q

/-- No integrability, reproduction, nonzero primitive, or invariant-line input
is requested separately from the actual branch of this calculated action. -/
-- Review role: MAIN | QuaternionicConvolutionReturn.no_branch
theorem no_branch (D : (proposal μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition μ label kernelIn extra next D s t ht

end Drk.FPL.QuaternionicConvolutionReturn
