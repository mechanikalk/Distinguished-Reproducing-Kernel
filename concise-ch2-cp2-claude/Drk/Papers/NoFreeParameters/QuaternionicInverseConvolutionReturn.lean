import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.NoFreeParameters.QuaternionicCoordinateRestriction

/-!
The existing literal inverse quaternionic kernel cannot reproduce by its own
carried-kernel convolution in quaternionic dimension at least two when the
sampling labels belong to the closed unit ball. The label type supplies the
radius bound, including boundary labels. The fixed positive measure and the
ordered full quaternionic products are exactly those of the actual action.

A transition supplies both integrability and the same-kernel reproduction
identity. The coordinate moment obstruction then applies, with no independent
integrability or reproduction hypotheses. The rest of the state can evolve
arbitrarily. This is an analytic obstruction to this specified convolution
construction. Exact pullback branches are different constructions and are not
claimed to provide this measure realization. No universal H kernel or action
identification is asserted.
-/

noncomputable section
namespace Drk.FPL.QuaternionicInverseConvolutionReturn

open Quaternion MeasureTheory Drk.DRK QuaternionicCoordinateRestriction

variable {ι Ω State : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- All sampling coordinates, with the actual total closed-ball radius bound. -/
-- Review role: SUPPORT | QuaternionicInverseConvolutionReturn.ClosedBall
def ClosedBall (ι : Type*) [Fintype ι] := {q : ι → ℍ // radius q ≤ 1}

-- Review role: SUPPORT | QuaternionicInverseConvolutionReturn.inverse_kernel_nonzero
theorem inverse_kernel_nonzero :
    (inverseKernel : (ι → ℍ) → (ι → ℍ) → ℍ) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  norm_num [inverseKernel] at h0

/-- Calculate convolution of the internally carried kernel under the same
measure, using the displayed left-to-right quaternionic multiplication. -/
-- Review role: BRIDGE | QuaternionicInverseConvolutionReturn.proposal
def proposal (μ : Measure Ω) (label : Ω → ClosedBall ι)
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal ((ι → ℍ) → (ι → ℍ) → ℍ) State :=
  CarriedKernelConvolution.proposal inverseKernel inverse_kernel_nonzero
    μ (fun x => (label x).val) (fun a b => a * b) kernelIn extra next

variable (μ : Measure Ω) (label : Ω → ClosedBall ι)
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (next : State → State)

/-- The actual transition supplies the analytic hypotheses of the existing
closed-ball coordinate obstruction, including the surviving H² carrier. -/
-- Review role: MAIN | QuaternionicInverseConvolutionReturn.no_transition
theorem no_transition (hdim : 2 ≤ Fintype.card ι)
    (D : (proposal μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  classical
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    inverseKernel inverse_kernel_nonzero μ (fun x => (label x).val)
    (fun a b => a * b) kernelIn extra next D h
  apply no_inverse_closed_ball_reproduction μ (fun x => (label x).val)
    (Filter.Eventually.of_forall (fun x => (label x).property))
    (fun p q _ _ => hi p q) _ hdim
  intro p q _ _
  exact congrFun (congrFun hr p) q

/-- No independent integral identity, primitive nonvanishing, scalar line, or
phase closure is required of a branch of this specified action. -/
-- Review role: MAIN | QuaternionicInverseConvolutionReturn.no_branch
theorem no_branch (hdim : 2 ≤ Fintype.card ι)
    (D : (proposal μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition μ label kernelIn extra next hdim D s t ht

end Drk.FPL.QuaternionicInverseConvolutionReturn
