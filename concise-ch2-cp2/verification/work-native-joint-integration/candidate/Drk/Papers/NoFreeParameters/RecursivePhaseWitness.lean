import Drk.Papers.NoFreeParameters.FinitePhaseObstruction
import Drk.Papers.NoFreeParameters.PhaseSectionCalculation
import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation

/-!
Finite phase witnesses in the actual produced content of one recursive action.

The concrete CH2 / CP2 calculation uses the existing state-generated successor
at every event. Its maintained kernel returns exactly throughout the history.
Opposite determinant phases give a nonzero two-evaluation witness at the first
event, while the witness vanishes at the second and fourth events. Thus the
criterion is existence of a detecting event, not detection at every event.

The generic bridge transports a verified whole-state symmetry through the
same successor by induction. The section readout may carry a scalar character.
It supplies finite-iterate covariance, not an unspecified generation formula,
phase coupling, or admission of a generic test packet.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RecursivePhaseWitness

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor PhaseSectionCalculation
open SuccessiveReturnEvaluation KernelJetCarrier FinitePhaseObstruction

/-- One retained half-axis section with the determinant phase carried by the state. -/
-- Review role: SUPPORT | RecursivePhaseWitness.phaseSeed
def phaseSeed (compact : Bool) (δ : ℂ) : State compact Unit :=
  phaseAxisCandidate compact Unit δ (fun _ => (1 / 2 : ℂ))

/-- Read actual indexed content after repeated applications of the SAME proposal. -/
-- Review role: SUPPORT | RecursivePhaseWitness.producedAfter
def producedAfter (compact : Bool) (m : ℕ) (δ : ℂ) : Section :=
  ((((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ)).content () : Section)

private theorem seed_admitted (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    (gluedDomain compact Unit).admitted (phaseSeed compact δ) :=
  phaseAxisCandidate_admitted compact Unit δ hδ (fun _ => (1 / 2 : ℂ))

private theorem seed_fixed_admitted (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    Admitted compact Unit δ ![1, 0] (phaseSeed compact δ) :=
  own_sector compact Unit (seed_admitted compact δ hδ)

private theorem seed_orbit_eq_fixed (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (m : ℕ) :
    ((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ) =
      ((proposal compact Unit δ ![1, 0]).successor^[m]) (phaseSeed compact δ) :=
  glued_orbit_eq_fixed compact Unit δ ![1, 0] hδ
    (by norm_num [Fin.sum_univ_two]) (seed_fixed_admitted compact δ hδ) m

/-- The same complete history keeps returning the maintained kernel exactly. -/
-- Review role: BRIDGE | RecursivePhaseWitness.section_orbit_exact_output
theorem section_orbit_exact_output (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (m : ℕ) :
    (gluedProposal compact Unit).action
        (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ)) =
      some (kernel compact 3,
        ((gluedProposal compact Unit).successor^[m + 1]) (phaseSeed compact δ)) := by
  exact DRK.RecursiveResponse.orbit_output (gluedProposal compact Unit)
    (gluedDomain compact Unit) (glued_branch compact Unit) (seed_admitted compact δ hδ) m

/-- The implemented recursive update preserves its stored determinant phase.
This is an identity of the actual constructor, not a choice of phase gauge. -/
-- Review role: BRIDGE | RecursivePhaseWitness.actual_orbit_phase
theorem actual_orbit_phase (compact : Bool) (δ : ℂ) (m : ℕ) :
    (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ)).phase = δ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ)).phase = δ
    exact ih

/-- The existing phaseCurve varies the stored phase of an input. When that
phase changes, it is not an event on this implemented discrete history.
No alternative time-dependent construction is excluded by this calculation. -/
-- Review role: BRIDGE | RecursivePhaseWitness.phase_curve_ne_actual_orbit
theorem phase_curve_ne_actual_orbit (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (t : ℝ) (hphase : Complex.exp ((t : ℂ) * Complex.I) ≠ 1) (m : ℕ) :
    phaseCurve compact Unit (phaseSeed compact δ) t ≠
      ((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ) := by
  intro heq
  have hp := congrArg (fun s : State compact Unit => s.phase) heq
  dsimp only at hp
  rw [actual_orbit_phase] at hp
  change Complex.exp ((t : ℂ) * Complex.I) * δ = δ at hp
  have hδ0 : δ ≠ 0 := by
    intro hz
    simp [hz] at hδ
  exact hphase (mul_right_cancel₀ hδ0 (hp.trans (one_mul δ).symm))

/-- Evaluate the actual first produced section, retaining its original amplitude. -/
-- Review role: BRIDGE | RecursivePhaseWitness.producedAfter_one_value
theorem producedAfter_one_value (compact : Bool) (δ : ℂ) (z : Vec) :
    producedAfter compact 1 δ z =
      if compact then (1 - z 1 * star (δ * (1 / 2))) ^ 3
      else ((1 + z 1 * star (δ * (1 / 2))) ^ 3)⁻¹ := by
  exact phaseAxisCandidate_successor_value compact Unit δ (fun _ => (1 / 2 : ℂ)) () z

/-- Opposite phases give a nonzero finite witness at an interior test point.
The two factors at the origin are evaluated, not imposed normalizations. -/
-- Review role: BRIDGE | RecursivePhaseWitness.one_event_phase_witness
theorem one_event_phase_witness (compact : Bool) :
    phaseWitness (producedAfter compact 1) (-1) 1 ![0, (1 / 2 : ℂ)] =
      if compact then (49 / 32 : ℂ) else (6272 / 3375 : ℂ) := by
  rw [phaseWitness]
  simp only [producedAfter_one_value]
  cases compact <;> norm_num

/-- The actual history has a positive event with a nonzero witness. -/
-- Review role: BRIDGE | RecursivePhaseWitness.eventually_nonzero_phase_witness
theorem eventually_nonzero_phase_witness (compact : Bool) :
    ∃ m : ℕ, 0 < m ∧
      phaseWitness (producedAfter compact m) (-1) 1 ![0, (1 / 2 : ℂ)] ≠ 0 := by
  refine ⟨1, by omega, ?_⟩
  rw [one_event_phase_witness]
  cases compact <;> norm_num

/-- Two actual updates give antipodal content independently of the stored phase. -/
-- Review role: BRIDGE | RecursivePhaseWitness.producedAfter_two
theorem producedAfter_two (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    producedAfter compact 2 δ = fun z =>
      ((axisCandidate compact Unit (fun _ => (1 / 2 : ℂ))).content () : Section) (-z) := by
  funext z
  unfold producedAfter
  rw [seed_orbit_eq_fixed compact δ hδ 2]
  change (((proposal compact Unit δ ![1, 0]).successor
    ((proposal compact Unit δ ![1, 0]).successor (phaseSeed compact δ))).content () : Section) z = _
  rw [actual_two_content compact Unit δ ![1, 0] (seed_fixed_admitted compact δ hδ) () z]
  rfl

/-- Four actual updates recover the input section independently of the stored phase. -/
-- Review role: BRIDGE | RecursivePhaseWitness.producedAfter_four
theorem producedAfter_four (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    producedAfter compact 4 δ =
      ((axisCandidate compact Unit (fun _ => (1 / 2 : ℂ))).content () : Section) := by
  unfold producedAfter
  rw [seed_orbit_eq_fixed compact δ hδ 4]
  change (((proposal compact Unit δ ![1, 0]).successor
    ((proposal compact Unit δ ![1, 0]).successor
      ((proposal compact Unit δ ![1, 0]).successor
        ((proposal compact Unit δ ![1, 0]).successor (phaseSeed compact δ))))).content () : Section) = _
  rw [actual_four_successors compact Unit δ ![1, 0] (seed_fixed_admitted compact δ hδ)]
  rfl

/-- A detecting first event need not remain detecting at the next evaluation. -/
-- Review role: BRIDGE | RecursivePhaseWitness.two_event_phase_witness_zero
theorem two_event_phase_witness_zero (compact : Bool) {η δ : ℂ}
    (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (z : Vec) :
    phaseWitness (producedAfter compact 2) η δ z = 0 := by
  simp only [phaseWitness, producedAfter_two compact η hη, producedAfter_two compact δ hδ]
  exact sub_self _

/-- Whole-state cycle closure does not require a nonzero phase witness at closure. -/
-- Review role: BRIDGE | RecursivePhaseWitness.four_event_phase_witness_zero
theorem four_event_phase_witness_zero (compact : Bool) {η δ : ℂ}
    (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (z : Vec) :
    phaseWitness (producedAfter compact 4) η δ z = 0 := by
  simp only [phaseWitness, producedAfter_four compact η hη, producedAfter_four compact δ hδ]
  exact sub_self _

section GenericHistory

variable {Kernel Whole : Type*} [Zero Kernel] [Zero Whole]

/-- A verified symmetry of one actual successor remains a symmetry of its
finite iterates. Renewal is supplied by the existing reproductive branch. -/
-- Review role: BRIDGE | RecursivePhaseWitness.successor_iterate_covariance
theorem successor_iterate_covariance (P : DRK.ClosureProposal Kernel Whole)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (act : Whole → Whole)
    (hstep : ∀ s, D.admitted s → P.successor (act s) = act (P.successor s))
    {s : Whole} (hs : D.admitted s) (m : ℕ) :
    (P.successor^[m]) (act s) = act ((P.successor^[m]) s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hstep _ (DRK.RecursiveResponse.orbit_admitted P D B hs m)

/-- Whole-state covariance propagates the section readout's scalar-character
law through the same reproductive history. No phase-detection premise occurs. -/
-- Review role: BRIDGE | RecursivePhaseWitness.iterate_weighted_phase_covariance
theorem iterate_weighted_phase_covariance {n : ℕ} (a : Fin n)
    (P : DRK.ClosureProposal Kernel Whole) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (seed : ℂ → Whole) (act : Matrix (Fin n) (Fin n) ℂ → Whole → Whole)
    (readout : Whole → (Fin n → ℂ) → ℂ)
    (hseed : ∀ δ : ℂ, ‖δ‖ = 1 → D.admitted (seed δ))
    (hseedAct : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 →
      U.mulVec (SymmetricCandidateStates.coordinateAnchor a) =
        SymmetricCandidateStates.coordinateAnchor a →
      ∀ δ : ℂ, ‖δ‖ = 1 → act U (seed δ) = seed (U.det * δ))
    (hstep : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 →
      U.mulVec (SymmetricCandidateStates.coordinateAnchor a) =
        SymmetricCandidateStates.coordinateAnchor a →
      ∀ s, D.admitted s → P.successor (act U s) = act U (P.successor s))
    (hreadout : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 →
      U.mulVec (SymmetricCandidateStates.coordinateAnchor a) =
        SymmetricCandidateStates.coordinateAnchor a →
      ∀ s, D.admitted s → ∃ χ : ℂ, ∀ z,
        readout (act U s) z = χ * readout s (U.conjTranspose.mulVec z))
    (m : ℕ) :
    WeightedPhaseCovariant a (fun δ => readout ((P.successor^[m]) (seed δ))) := by
  intro U hU hfix δ hδ
  obtain ⟨χ, hχ⟩ := hreadout U hU hfix _
    (DRK.RecursiveResponse.orbit_admitted P D B (hseed δ hδ) m)
  refine ⟨χ, ?_⟩
  intro z
  change readout ((P.successor^[m]) (seed (U.det * δ))) z =
    χ * readout ((P.successor^[m]) (seed δ)) (U.conjTranspose.mulVec z)
  rw [← hseedAct U hU hfix δ hδ,
    successor_iterate_covariance P D B (act U) (hstep U hU hfix) (hseed δ hδ) m]
  exact hχ z

/-- A nonzero finite witness at some positive event of this SAME history is
enough; no requirement is imposed that every later event remain detecting. -/
-- Review role: ALTERNATIVE | RecursivePhaseWitness.dimension_two_of_eventual_phase_witness
theorem dimension_two_of_eventual_phase_witness {n : ℕ} (a b : Fin n) (hba : b ≠ a)
    (P : DRK.ClosureProposal Kernel Whole) (seed : ℂ → Whole)
    (readout : Whole → (Fin n → ℂ) → ℂ) {η δ : ℂ}
    (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (r : ℂ)
    (hfuture : ∃ m : ℕ, 0 < m ∧
      WeightedPhaseCovariant a (fun θ => readout ((P.successor^[m]) (seed θ))) ∧
      phaseWitness (fun θ => readout ((P.successor^[m]) (seed θ))) η δ
        (r • SymmetricCandidateStates.coordinateAnchor b) ≠ 0) : n = 2 := by
  obtain ⟨m, _, hcov, hne⟩ := hfuture
  exact dimension_two_of_phaseWitness a b hba
    (fun θ => readout ((P.successor^[m]) (seed θ))) hcov hη hδ r hne

end GenericHistory

end Drk.FPL.RecursivePhaseWitness
