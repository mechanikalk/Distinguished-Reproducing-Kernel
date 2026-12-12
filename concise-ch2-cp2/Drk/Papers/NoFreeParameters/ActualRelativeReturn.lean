import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations
import Drk.Papers.NoFreeParameters.TraceReturn
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
An identity-base matrix curve read from actual outputs of the existing
CH2/CP2 reproductive construction. The input's carried determinant phase is
varied; its actual return is compared with the return at the base input.

This comparison is not the one-step return itself and the phase parameter is
not identified with discrete reproductive time. In particular, the resulting
velocity diag(-i,i) is different from the quarter-return matrix. Both the
comparison and the one-step transport have determinant one; neither determinant
is the input frame phase.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualRelativeReturn

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open PhaseSectionCalculation GeneratedSectionPresentations KernelJetCarrier
open scoped ActualStateTopology

/-- The existing admitted phase variation of an axis packet. -/
-- Review role: SUPPORT | ActualRelativeReturn.source
def source (compact : Bool) (Index : Type*) (δ : ℂ) (r : Index → ℂ) (t : ℝ) :=
  phaseCurve compact Index (phaseAxisCandidate compact Index δ r) t

/-- The complete actual pair output, with no new successor formula. -/
-- Review role: SUPPORT | ActualRelativeReturn.actualOutput
def actualOutput (compact : Bool) (Index : Type*) (δ : ℂ) (r : Index → ℂ) (t : ℝ) :=
  (gluedKernel compact Index (source compact Index δ r t),
    (gluedProposal compact Index).successor (source compact Index δ r t))

/-- Compare the regenerated return of an output with the base return. -/
-- Review role: SUPPORT | ActualRelativeReturn.matrixReadout
def matrixReadout {compact : Bool} {Index : Type*} (δ : ℂ)
    (y : Kernel × State compact Index) : Matrix (Fin 2) (Fin 2) ℂ :=
  stateGenerator y.2 * (sharedReturn δ ![1, 0]).conjTranspose

/-- The actual matrix readout is continuous in the topology retaining every whole-state field. -/
-- Review role: BRIDGE | ActualRelativeReturn.matrixReadout_continuous
theorem matrixReadout_continuous {compact : Bool} {Index : Type*} (δ : ℂ) :
    Continuous (matrixReadout (compact := compact) (Index := Index) δ) :=
  ActualStateTopology.continuous_relativeReadout _

/-- This matrix is read from the actual produced whole state. -/
-- Review role: SUPPORT | ActualRelativeReturn.comparison
def comparison (compact : Bool) (Index : Type*) (δ : ℂ) (r : Index → ℂ) (t : ℝ) :=
  matrixReadout δ (actualOutput compact Index δ r t)

/-- Every input of the comparison remains on the same admitted branch. -/
-- Review role: BRIDGE | ActualRelativeReturn.source_admitted
theorem source_admitted (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ) :
    GluedAdmitted compact Index (source compact Index δ r t) :=
  phase_curve_admitted compact Index (phaseAxisCandidate_admitted compact Index δ hδ r) t

/-- The comparison's readout is attached to the existing proposal's action. -/
-- Review role: BRIDGE | ActualRelativeReturn.actual_output
theorem actual_output (compact : Bool) (Index : Type*) (δ : ℂ)
    (r : Index → ℂ) (t : ℝ) :
    (gluedProposal compact Index).action (source compact Index δ r t) =
      some (actualOutput compact Index δ r t) := rfl

/-- Every allowed finite expansion gives this same matrix readout at every stage. -/
-- Review role: BRIDGE | ActualRelativeReturn.presentation_readout
theorem presentation_readout (compact : Bool) (Index : Type*) (δ : ℂ)
    (r : Index → ℂ) (t : ℝ) (p : Presentation (source compact Index δ r t)) (j : ℕ) :
    matrixReadout δ ((presentations compact Index).value (source compact Index δ r t) p j) =
      comparison compact Index δ r t := by
  change matrixReadout δ (value _ p) = _
  rw [value_eq_actual_output]
  rfl

/-- Calculate the relative return directly from the two actual regenerated matrices. -/
-- Review role: BRIDGE | ActualRelativeReturn.comparison_formula
theorem comparison_formula (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ) :
    comparison compact Index δ r t =
      (!![Complex.exp (-((t : ℂ) * Complex.I)), 0;
          0, Complex.exp ((t : ℂ) * Complex.I)] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hs := source_admitted compact Index δ hδ r t
  have hd : (starRingEnd ℂ) δ * δ = 1 := by
    have hsq : Complex.normSq δ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hδ]
      norm_num
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hsq
    simpa [Complex.normSq_eq_conj_mul_self, Complex.star_def] using hc
  change stateGenerator ((gluedProposal compact Index).successor _) * _ = _
  rw [glued_actual_successor, glued_generator compact Index hs]
  change sharedReturn (Complex.exp ((t : ℂ) * Complex.I) * δ) ![1, 0] *
    (sharedReturn δ ![1, 0]).conjTranspose = _
  rw [coordinate_phase_return, coordinate_phase_return]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      map_mul, ← Complex.exp_conj, mul_assoc, hd,
      show δ * (starRingEnd ℂ) δ = 1 by simpa [mul_comm] using hd]

/-- The actual relative comparison starts at the identity, unlike the one-step return. -/
-- Review role: BRIDGE | ActualRelativeReturn.comparison_zero
theorem comparison_zero (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) : comparison compact Index δ r 0 = 1 := by
  rw [comparison_formula compact Index δ hδ r]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The transport comparison is determinant one, not determinant delta. -/
-- Review role: BRIDGE | ActualRelativeReturn.comparison_det_one
theorem comparison_det_one (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ) :
    (comparison compact Index δ r t).det = 1 := by
  rw [comparison_formula compact Index δ hδ r]
  simp [Matrix.det_fin_two, ← Complex.exp_add]

/-- The varied frame phase is retained by the actual successor; it is not the comparison determinant. -/
-- Review role: BRIDGE | ActualRelativeReturn.successor_phase_return
theorem successor_phase_return (compact : Bool) (Index : Type*) (δ : ℂ)
    (r : Index → ℂ) (t : ℝ) :
    (asPacket compact Index ((gluedProposal compact Index).successor
      (source compact Index δ r t))).determinantPhase =
      (asPacket compact Index (source compact Index δ r t)).determinantPhase := rfl

/-- The same actual source/output phase obeys transport by the calculated determinant-one comparison. -/
-- Review role: BRIDGE | ActualRelativeReturn.actual_phase_transport
theorem actual_phase_transport (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ) :
    (asPacket compact Index (actualOutput compact Index δ r t).2).determinantPhase =
      (SymmetricCandidateStates.transport
        (matrixReadout δ (actualOutput compact Index δ r t))
        (asPacket compact Index (source compact Index δ r t))).determinantPhase := by
  change (source compact Index δ r t).phase =
    (comparison compact Index δ r t).det * (source compact Index δ r t).phase
  rw [comparison_det_one compact Index δ hδ r, one_mul]

/-- The input frame phase is nonzero at every parameter value, allowing exact scalar cancellation. -/
-- Review role: BRIDGE | ActualRelativeReturn.source_phase_ne_zero
theorem source_phase_ne_zero (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) (t : ℝ) :
    (asPacket compact Index (source compact Index δ r t)).determinantPhase ≠ 0 := by
  have hn := (source_admitted compact Index δ hδ r t).2.1
  change (source compact Index δ r t).phase ≠ 0
  intro hz
  rw [hz, norm_zero] at hn
  norm_num at hn

/-- The computed velocity of the relative comparison. -/
-- Review role: SUPPORT | ActualRelativeReturn.velocity
def velocity : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, Complex.I]

/-- The actual quarter return exchanges the two opposite phase-weight spaces. -/
-- Review role: MAIN | ActualRelativeReturn.quarter_anticommutes_velocity
theorem quarter_anticommutes_velocity (δ : ℂ) :
    sharedReturn δ ![1, 0] * velocity = -(velocity * sharedReturn δ ![1, 0]) := by
  rw [coordinate_phase_return]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [velocity, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A nonzero carried phase makes this anticommutation nontrivial. -/
-- Review role: MAIN | ActualRelativeReturn.quarter_not_commute_velocity
theorem quarter_not_commute_velocity (δ : ℂ) (hδ : δ ≠ 0) :
    ¬ Commute (sharedReturn δ ![1, 0]) velocity := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h.eq
  rw [coordinate_phase_return] at hentry
  simp [velocity, Matrix.mul_apply, Fin.sum_univ_two] at hentry
  have hzero : δ * Complex.I = 0 := by linear_combination hentry / 2
  exact (mul_ne_zero hδ Complex.I_ne_zero) hzero

/-- The relative phase velocity is not supplied by the real Euler algebra
generated by the actual one-step return. The nonzero phase is already a
consequence of the admitted unit frame. -/
-- Review role: MAIN | ActualRelativeReturn.velocity_not_mem_quarter_algebra
theorem velocity_not_mem_quarter_algebra (δ : ℂ) (hδ : δ ≠ 0) :
    velocity ∉ Algebra.adjoin ℝ {sharedReturn δ ![1, 0]} := by
  intro h
  exact quarter_not_commute_velocity δ hδ (Algebra.commute_of_mem_adjoin_self h)

/-- Differentiate the calculated actual-output comparison, not a limit sequence. -/
-- Review role: BRIDGE | ActualRelativeReturn.comparison_hasDerivAt_zero
theorem comparison_hasDerivAt_zero (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    HasDerivAt (comparison compact Index δ r) velocity 0 := by
  have ho : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simp only [comparison_formula compact Index δ hδ r]
  fin_cases i <;> fin_cases j
  · simpa [velocity] using ((ho.mul_const Complex.I).neg.cexp)
  · simpa [velocity] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · simpa [velocity] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · simpa [velocity] using ((ho.mul_const Complex.I).cexp)

/-- The calculated relative velocity is skew-Hermitian and has nonzero scalar square. -/
-- Review role: BRIDGE | ActualRelativeReturn.velocity_algebra
theorem velocity_algebra : velocity.conjTranspose = -velocity ∧
    velocity * velocity = -1 ∧ velocity ≠ 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [velocity, Matrix.conjTranspose_apply]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [velocity, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hz
    have h := congrFun (congrFun hz 0) 0
    simp [velocity] at h

/-- Trace balance follows by differentiating determinant one of this same actual curve. -/
-- Review role: BRIDGE | ActualRelativeReturn.velocity_trace_zero
theorem velocity_trace_zero (compact : Bool) (Index : Type*) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (r : Index → ℂ) : velocity.trace = 0 := by
  exact TraceReturn.trace_zero_of_determinant_one _ _
    (comparison_zero compact Index δ hδ r)
    (comparison_hasDerivAt_zero compact Index δ hδ r)
    (Filter.Eventually.of_forall (comparison_det_one compact Index δ hδ r))

end Drk.FPL.ActualRelativeReturn
