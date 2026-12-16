import Drk.Papers.NoFreeParameters.QuaternionicInverseConvolutionReturn
import Drk.Papers.NoFreeParameters.QuaternionicRelativeConstruction

noncomputable section
open Quaternion MeasureTheory Drk.DRK.CarriedKernelConvolution
open Drk.FPL.QuaternionicCoordinateRestriction
open Drk.FPL.QuaternionicInverseConvolutionReturn

-- The dimension-two carrier left by the full pair quadratic is already
-- excluded for this actual analytic construction, with arbitrary state update.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → ClosedBall (Fin 2))
    (kernelIn : S → (Fin 2 → ℍ) → (Fin 2 → ℍ) → ℍ)
    (extra : S → Prop) (next : S → S)
    (D : (Drk.FPL.QuaternionicInverseConvolutionReturn.proposal
      μ label kernelIn extra next).AdmittedDomain) : ¬ D.ReproductiveBranch :=
  no_branch μ label kernelIn extra next (by simp) D

-- Pin the analytic obstruction to the SAME surviving inverse pair history:
-- the stored kernel, phase predicate and vector-content step are unchanged.
-- Its calculated pullback branch exists, while this convolution realization
-- under any fixed closed-ball sampling measure cannot have a branch.
example {Ω Index : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → ClosedBall (Fin 2))
    (D : (Drk.FPL.QuaternionicInverseConvolutionReturn.proposal μ label
      (fun s : Drk.FPL.QuaternionicRelativeConstruction.State Index => s.kernelIn)
      (fun s => Drk.FPL.QuaternionicRelativeConstruction.phaseAllowed false s.phase)
      Drk.FPL.QuaternionicRelativeConstruction.step).AdmittedDomain) :
    (Drk.FPL.QuaternionicRelativeConstruction.domain false Index).ReproductiveBranch ∧
      ¬ D.ReproductiveBranch := by
  constructor
  · exact Drk.FPL.QuaternionicRelativeConstruction.branch false Index
  · exact no_branch μ label _ _ _ (by simp) D

-- Boundary-supported measures are included by the label type.
private def boundaryLabel : ClosedBall (Fin 2) :=
  ⟨![1, 0], by norm_num [radius, Fin.sum_univ_two]⟩

example : radius boundaryLabel.val = 1 := by
  norm_num [boundaryLabel, radius, Fin.sum_univ_two]

-- The actual Dirac integral retains the full ordered product of this same
-- inverse kernel, without a real-part projection or reassociation.
example (p q : Fin 2 → ℍ) :
    convolution (Measure.dirac ()) (fun _ : Unit => boundaryLabel.val)
      (fun a b : ℍ => a * b) inverseKernel p q =
      inverseKernel p boundaryLabel.val * inverseKernel boundaryLabel.val q := by
  simp [convolution]

-- The zero measure has a technically defined zero output, so it cannot
-- silently supply the maintained inverse kernel, whose origin value is one.
example (s : Bool) :
    (Drk.FPL.QuaternionicInverseConvolutionReturn.proposal
      (0 : Measure Unit) (fun _ => boundaryLabel)
      (fun _ : Bool => (inverseKernel : (Fin 2 → ℍ) → (Fin 2 → ℍ) → ℍ))
      (fun _ => True) Bool.not).action s = some (0, !s) := by
  simp [Drk.FPL.QuaternionicInverseConvolutionReturn.proposal,
    Drk.DRK.CarriedKernelConvolution.proposal, IntegrableKernel]
  funext p q
  simp [convolution]

-- Dimension has content: the empty coordinate kernel is constant one and
-- admits a nonempty Dirac convolution branch with an evolving Bool state.
private def emptyProposal := Drk.FPL.QuaternionicInverseConvolutionReturn.proposal
  (Measure.dirac ())
  (fun _ : Unit => (⟨0, by simp [radius]⟩ : ClosedBall (Fin 0)))
  (fun _ : Bool => (inverseKernel : (Fin 0 → ℍ) → (Fin 0 → ℍ) → ℍ))
  (fun _ => True) Bool.not

private theorem empty_output (s : Bool) :
    emptyProposal.action s = some (emptyProposal.kernel, !s) := by
  simp [emptyProposal, Drk.FPL.QuaternionicInverseConvolutionReturn.proposal,
    Drk.DRK.CarriedKernelConvolution.proposal, IntegrableKernel, inverseKernel]
  funext x y
  simp [convolution, inverseKernel]

private def emptyDomain : emptyProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun {s} _ => ⟨_, empty_output s⟩
  carries := fun _ => ⟨rfl, trivial⟩
  prior := fun {s} _ => ⟨!s, trivial, by simpa using empty_output (!s)⟩

private theorem emptyBranch : emptyDomain.ReproductiveBranch where
  nonempty := ⟨false, trivial⟩
  continues := fun {s} _ => ⟨!s, trivial, empty_output s, trivial⟩

#print axioms inverse_kernel_nonzero
#print axioms no_transition
#print axioms no_branch
#print axioms emptyBranch
