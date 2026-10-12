import Drk.Papers.NoFreeParameters.ActualGeneratorComplexStructureAudit
import Drk.Papers.NoFreeParameters.RecursivePhaseWitness

/-! The same actual admitted return is a complex structure algebraically,
but it does not induce the complex structure of the spatial marker quotient.
The independently constructed relative-phase comparison is a positive control. -/

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualBoundaryJetDescent
open ActualBoundaryPhasePlane ActualRelativePhaseGenerator ActualRelativeScalarReadout
open ActualGeneratorComplexStructureAudit

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (RecursivePhaseWitness.phaseSeed compact 1) :=
  PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit 1
    (by norm_num) (fun _ => (1 / 2 : ℂ))

-- Nonvacuous admitted examples on BOTH faces, with their different jet scales.
example : let s := RecursivePhaseWitness.phaseSeed true 1
    actualJet s ((sharedReturn s.phase s.direction).mulVec (producedAnchor s)) = 0 ∧
    actualJet s (producedAnchor s) = (75 / 64 : ℂ) := by
  dsimp only
  constructor
  · exact actualJet_after_return_output (seed_admitted true)
  · rw [actualJet_on_output (seed_admitted true)]
    norm_num [scalarVelocity]

example : let s := RecursivePhaseWitness.phaseSeed false 1
    actualJet s ((sharedReturn s.phase s.direction).mulVec (producedAnchor s)) = 0 ∧
    actualJet s (producedAnchor s) = (64 / 27 : ℂ) := by
  dsimp only
  constructor
  · exact actualJet_after_return_output (seed_admitted false)
  · rw [actualJet_on_output (seed_admitted false)]
    norm_num [scalarVelocity]

-- Q² = -I itself holds for exactly the Q that fails the evaluator identity.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    sharedReturn s.phase s.direction * sharedReturn s.phase s.direction = -1 ∧
    actualJet s ((sharedReturn s.phase s.direction).mulVec (producedAnchor s)) ≠
      Complex.I * actualJet s (producedAnchor s) := by
  exact ⟨CarriedAnchorFrame.tangentGenerator_square hs.2.1 hs.2.2,
    one_step_not_complex_linear hs⟩

-- The relative quarter is detected by the very SAME unrenormalized jet.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualJet s ((comparison s (Real.pi / 2)).mulVec (producedAnchor s)) =
      Complex.I * (-(scalarVelocity compact : ℂ)) ∧
    actualJet s ((comparison s (Real.pi / 2)).mulVec (producedAnchor s)) ≠ 0 := by
  have hmem : producedAnchor s ∈ actualPlane s := Submodule.subset_span (by simp)
  have h : actualJet s ((comparison s (Real.pi / 2)).mulVec (producedAnchor s)) =
      Complex.I * (-(scalarVelocity compact : ℂ)) := by
    rw [quarter_on_plane hs hmem, actualJet_eq,
      markerJet_on_complex_line (producedAnchor_normSq hs)]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  exact mul_ne_zero Complex.I_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (scalarVelocity_nonzero compact)))

-- Choosing a different real-linear scalar action cannot repair the quotient:
-- Q does not preserve the kernel of this existing evaluation jet.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (J : ℂ →ₗ[ℝ] ℂ)
    (hJ : ∀ v : Vec,
      actualJet s ((sharedReturn s.phase s.direction).mulVec v) = J (actualJet s v)) :
    False := no_scalar_descent hs J hJ

#print axioms actualJet_on_output
#print axioms actualJet_after_return_output
#print axioms one_step_not_complex_linear
#print axioms no_scalar_descent
