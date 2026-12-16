import Drk.Papers.NoFreeParameters.QuaternionicCandidateRuleExclusion

noncomputable section
open Quaternion MeasureTheory Drk.DRK Drk.FPL
open QuaternionicCompactFrameRestriction
open QuaternionicCandidateRuleExclusion

-- The smallest excluded homogeneous row has two quaternion coordinates.
-- All ambient samples and arbitrary whole-state evolution remain available.
example {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (sample : Ω → Fin 2 → ℍ)
    (kernelIn : S → (Fin 2 → ℍ) → (Fin 2 → ℍ) → ℍ)
    (extra : S → Prop) (next : S → S)
    (D : (homogeneousProposal μ sample kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := no_branch μ sample kernelIn extra next (by simp) D

-- The required compact face suffices to reject a joint compact/inverse
-- candidate already in affine dimension one. No assertion rules out the
-- inverse face by itself in this dimension.
example {Ω S : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (sample : Ω → Fin 1 → ℍ)
    (label : Ω → QuaternionicInverseConvolutionReturn.ClosedBall (Fin 1))
    (kernelIn : S → (Fin 1 → ℍ) → (Fin 1 → ℍ) → ℍ)
    (extra : S → Prop) (next : S → S)
    (Dc : (QuaternionicConvolutionReturn.proposal μ sample kernelIn extra next).AdmittedDomain)
    (Di : (QuaternionicInverseConvolutionReturn.proposal μ label kernelIn extra next).AdmittedDomain) :
    ¬ (Dc.ReproductiveBranch ∧ Di.ReproductiveBranch) := by
  intro h
  exact QuaternionicConvolutionReturn.no_branch μ sample kernelIn extra next Dc h.1

-- A nonzero ambient sample outside the probed two-plane has zero projection.
-- It remains in the original integral and contributes its calculated zero.
example (p q : QuaternionicCompactNormCubic.Label) :
    ambientKernel (insertFrame (0 : Fin 3) 1 (QuaternionicCompactNormCubic.frame p))
        (Pi.single (2 : Fin 3) (⟨0,1,0,0⟩ : ℍ)) *
      ambientKernel (Pi.single (2 : Fin 3) (⟨0,1,0,0⟩ : ℍ))
        (insertFrame (0 : Fin 3) 1 (QuaternionicCompactNormCubic.frame q)) = 0 := by
  rw [ambient_product_reduction]
  simp [projectFrame, pairScale]

-- The raw sampling constructor includes the infinity frame without an
-- affine-chart assumption or a modified measure.
example (p q : Fin 2 → ℍ) :
    CarriedKernelConvolution.convolution (Measure.dirac ())
      (fun _ : Unit => (![0,1] : Fin 2 → ℍ)) (fun a b : ℍ => a*b) ambientKernel p q =
      ambientKernel p ![0,1] * ambientKernel ![0,1] q := by
  simp [CarriedKernelConvolution.convolution]

-- Sharp range control: one homogeneous coordinate has an actual Dirac
-- reproductive branch, with freely evolving Bool content.
private def oneProposal := homogeneousProposal (Measure.dirac ())
  (fun _ : Unit => (fun _ : Fin 1 => (1 : ℍ)))
  (fun _ : Bool => (ambientKernel : (Fin 1 → ℍ) → (Fin 1 → ℍ) → ℍ))
  (fun _ => True) Bool.not

private theorem one_product (p q : Fin 1 → ℍ) :
    ambientKernel p (fun _ => 1) * ambientKernel (fun _ => 1) q = ambientKernel p q := by
  simp [ambientKernel, ambientPair, map_mul, smul_smul]
  rw [mul_comm (normSq (q 0)) (normSq (p 0))]

private theorem one_output (s : Bool) :
    oneProposal.action s = some (oneProposal.kernel, !s) := by
  simp [oneProposal, homogeneousProposal, CarriedKernelConvolution.proposal,
    CarriedKernelConvolution.IntegrableKernel]
  funext p q
  simpa [CarriedKernelConvolution.convolution] using one_product p q

private def oneDomain : oneProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun {s} _ => ⟨_, one_output s⟩
  carries := fun _ => ⟨rfl, trivial⟩
  prior := fun {s} _ => ⟨!s, trivial, by simpa using one_output (!s)⟩

private theorem one_branch : oneDomain.ReproductiveBranch where
  nonempty := ⟨false, trivial⟩
  continues := fun {s} _ => ⟨!s, trivial, one_output s, trivial⟩

#print axioms homogeneous_kernel_nonzero
#print axioms no_transition
#print axioms no_branch
#print axioms one_branch
