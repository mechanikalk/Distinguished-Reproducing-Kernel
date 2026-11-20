import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.NoFreeParameters.QuaternionicCompactFrameRestriction

/-!
Direct rule failure for the quaternionic compact homogeneous norm-cubic
constructor, in arbitrary finite homogeneous dimension at least two.
The retained proofs use the same positive measure and every ambient sample,
including samples at infinity and samples off the tested coordinate plane.

Only unrelated affine/inverse imports and their documentary references were
removed from this paper copy. All declarations and proofs are unchanged.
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

end Drk.FPL.QuaternionicCandidateRuleExclusion
