import Drk.Papers.NoFreeParameters.QuaternionicConvolutionReturn

noncomputable section
open Quaternion MeasureTheory Drk.DRK.CarriedKernelConvolution
open Drk.FPL.QuaternionicCoordinateRestriction
open Drk.FPL.QuaternionicConvolutionReturn

#print axioms compact_kernel_nonzero
#print axioms no_transition
#print axioms no_branch

-- Arbitrary sampling labels retain all three quaternionic coordinates.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Fin 3 → ℍ)
    (kernelIn : S → (Fin 3 → ℍ) → (Fin 3 → ℍ) → ℍ)
    (extra : S → Prop) (next : S → S)
    (D : (Drk.FPL.QuaternionicConvolutionReturn.proposal
      μ label kernelIn extra next).AdmittedDomain) : ¬ D.ReproductiveBranch :=
  no_branch μ label kernelIn extra next D

-- A Dirac sample preserves the FULL ordered product: i*j=k, not j*i=-k.
example : convolution (Measure.dirac ()) (fun _ : Unit => false)
    (fun a b : ℍ => a * b)
    (fun p q : Bool => if p then (⟨0,1,0,0⟩ : ℍ)
      else if q then (⟨0,0,1,0⟩ : ℍ) else 0) true true =
      (⟨0,0,0,1⟩ : ℍ) := by
  ext <;> norm_num [convolution]

-- Empty coordinate carriers are excluded for a reason: their K is constant.
private def emptyProposal := Drk.FPL.QuaternionicConvolutionReturn.proposal
  (Measure.dirac ()) (fun _ : Unit => (0 : Fin 0 → ℍ))
  (fun _ : Bool => (compactKernel : (Fin 0 → ℍ) → (Fin 0 → ℍ) → ℍ))
  (fun _ => True) Bool.not

private theorem empty_output (s : Bool) :
    emptyProposal.action s = some (emptyProposal.kernel, !s) := by
  simp [emptyProposal, Drk.FPL.QuaternionicConvolutionReturn.proposal,
    Drk.DRK.CarriedKernelConvolution.proposal, IntegrableKernel, compactKernel]
  funext x y
  simp [convolution, compactKernel]

private def emptyDomain : emptyProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun {s} _ => ⟨_, empty_output s⟩
  carries := fun _ => ⟨rfl, trivial⟩
  prior := fun {s} _ => ⟨!s, trivial, by simpa using empty_output (!s)⟩

private theorem emptyBranch : emptyDomain.ReproductiveBranch where
  nonempty := ⟨false, trivial⟩
  continues := fun {s} _ => ⟨!s, trivial, empty_output s, trivial⟩

#print axioms emptyBranch
