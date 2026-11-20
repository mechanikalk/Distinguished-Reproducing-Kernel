import Drk.Papers.NoFreeParameters.ActualRelativeReturn

noncomputable section
open Drk.FPL Drk.FPL.ActualRelativeReturn
open GlobalReturnSuccessor IntrinsicPhaseSuccessor PhaseSectionCalculation
open GeneratedSectionPresentations

#print axioms matrixReadout_continuous
#print axioms source_admitted
#print axioms ActualRelativeReturn.actual_output
#print axioms presentation_readout
#print axioms comparison_formula
#print axioms comparison_zero
#print axioms comparison_det_one
#print axioms successor_phase_return
#print axioms actual_phase_transport
#print axioms source_phase_ne_zero
#print axioms comparison_hasDerivAt_zero
#print axioms velocity_algebra
#print axioms velocity_trace_zero
#print axioms quarter_anticommutes_velocity
#print axioms quarter_not_commute_velocity
#print axioms velocity_not_mem_quarter_algebra

-- The actual admitted phase curve supplies nonzero phase; no extra selection
-- condition is needed to separate its velocity from the quarter-return algebra.
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (r : Index → ℂ) (t : ℝ) :
    velocity ∉ Algebra.adjoin ℝ
      {sharedReturn (source compact Index δ r t).phase ![1, 0]} := by
  exact velocity_not_mem_quarter_algebra _
    (source_phase_ne_zero compact Index δ hδ r t)

-- The phase i remains in the produced state even though the relative transport
-- has determinant one. The identity-base comparison does not freeze the actual anchor.
example (compact : Bool) :
    (actualOutput compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0).2.phase = Complex.I ∧
      (actualOutput compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0).2.direction =
        ![0, -Complex.I] ∧
      comparison compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0 = 1 ∧
      (comparison compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0).det = 1 := by
  have hsource : source compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0 =
      phaseAxisCandidate compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) :=
    phase_curve_zero compact Unit _
  refine ⟨?_, ?_, comparison_zero compact Unit Complex.I (by norm_num) _,
    comparison_det_one compact Unit Complex.I (by norm_num) _ 0⟩
  · change (source compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0).phase = Complex.I
    rw [hsource]
    rfl
  · change ((gluedProposal compact Unit).successor _).direction = _
    rw [hsource]
    exact phaseAxisCandidate_successor_direction compact Unit Complex.I _

-- The phase-comparison velocity must never be silently identified with the
-- actual one-step quarter return, even when both have square -I and trace zero.
example (δ : ℂ) : sharedReturn δ ![1, 0] ≠ velocity := by
  intro heq
  rw [coordinate_phase_return] at heq
  have h := congrFun (congrFun heq 0) 0
  norm_num [velocity] at h

-- An arbitrary allowed expansion of the non-real-phase input has the same
-- identity-base readout; the presentation coefficients are not restricted.
example (compact : Bool)
    (p : Presentation (source compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0))
    (j : ℕ) :
    matrixReadout Complex.I ((presentations compact Unit).value
      (source compact Unit Complex.I (fun _ => (1 / 2 : ℂ)) 0) p j) = 1 := by
  rw [presentation_readout]
  exact comparison_zero compact Unit Complex.I (by norm_num) _
