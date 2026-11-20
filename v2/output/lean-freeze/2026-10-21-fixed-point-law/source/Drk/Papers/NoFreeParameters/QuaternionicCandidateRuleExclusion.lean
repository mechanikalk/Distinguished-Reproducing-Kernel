import Drk.Papers.NoFreeParameters.QuaternionicConvolutionReturn
import Drk.Papers.NoFreeParameters.QuaternionicInverseConvolutionReturn
import Drk.Papers.NoFreeParameters.QuaternionicCompactFrameRestriction

/-!
Direct rule failure for the specified quaternionic compact homogeneous
constructor, in arbitrary finite homogeneous dimension at least two. The
kernel is the existing full norm-cubic ambient kernel; the return is the
existing guarded convolution of the kernel actually carried by the input.
All ambient samples and the same fixed positive measure are retained.

The four supported compact probes detect failure of this actual return,
including samples at infinity, samples off their coordinate plane, and zero
projections. Their scale produces a nonnegative weight within the original
integral, not a replacement measure or a restriction to the probe plane.

Together with QuaternionicConvolutionReturn.no_branch (nonempty affine H
coordinates), this supplies the compact-face obstruction for a joint
compact/noncompact candidate required to obey that same reproduction rule.
No separate one-dimensional inverse-kernel exclusion is needed for that
joint failure. QuaternionicInverseConvolutionReturn.no_branch independently
covers the inverse constructor in dimension at least two with closed-ball
samples. These are specified constructor exclusions, not classification of
unknown quaternionic kernels or failure of their distinct pullback actions.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCandidateRuleExclusion

open Quaternion MeasureTheory Drk.DRK
open QuaternionicCompactFrameRestriction
open QuaternionicCompactNormCubic (frame probe)

variable {ι Ω State : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

/-- A nonempty homogeneous coordinate carrier has a nonzero actual kernel. -/
-- Review role: SUPPORT | QuaternionicCandidateRuleExclusion.homogeneous_kernel_nonzero
theorem homogeneous_kernel_nonzero :
    (ambientKernel : (ι → ℍ) → (ι → ℍ) → ℍ) ≠ 0 := by
  classical
  let a : ι := Classical.choice inferInstance
  let e : ι → ℍ := Pi.single a 1
  intro h
  have hh := congrArg (fun K : (ι → ℍ) → (ι → ℍ) → ℍ => K e e) h
  simp [ambientKernel, ambientPair, e, Pi.single_apply] at hh

/-- The SAME full homogeneous kernel and ordered quaternion product generate
this action. Extra whole-state content may evolve by any specified successor. -/
-- Review role: BRIDGE | QuaternionicCandidateRuleExclusion.homogeneousProposal
def homogeneousProposal (μ : Measure Ω) (sample : Ω → ι → ℍ)
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal ((ι → ℍ) → (ι → ℍ) → ℍ) State :=
  CarriedKernelConvolution.proposal ambientKernel homogeneous_kernel_nonzero
    μ sample (fun a b => a * b) kernelIn extra next

variable (μ : Measure Ω) (sample : Ω → ι → ℍ)
    (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
    (extra : State → Prop) (next : State → State)

/-- A single actual transition supplies both integrability and exact return
for all four supported probes. Their existing same-measure calculation
contradicts it; no analytic identity or primitive assumption is supplied. -/
-- Review role: MAIN | QuaternionicCandidateRuleExclusion.no_transition
theorem no_transition (hdim : 2 ≤ Fintype.card ι)
    (D : (homogeneousProposal μ sample kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  classical
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    ambientKernel homogeneous_kernel_nonzero μ sample (fun a b => a * b)
    kernelIn extra next D h
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  apply no_ambient_reproduction μ sample i j hij
  · intro a b
    exact hi (insertFrame i j (frame (probe a))) (insertFrame i j (frame (probe b)))
  · intro a b
    exact congrFun (congrFun hr (insertFrame i j (frame (probe a))))
      (insertFrame i j (frame (probe b)))

/-- The compact homogeneous face cannot be a reproductive branch of this
specified rule. Consequently it cannot be the required compact face of a
joint candidate satisfying that rule, regardless of the other face's status. -/
-- Review role: MAIN | QuaternionicCandidateRuleExclusion.no_branch
theorem no_branch (hdim : 2 ≤ Fintype.card ι)
    (D : (homogeneousProposal μ sample kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition μ sample kernelIn extra next hdim D s t ht

end Drk.FPL.QuaternionicCandidateRuleExclusion
