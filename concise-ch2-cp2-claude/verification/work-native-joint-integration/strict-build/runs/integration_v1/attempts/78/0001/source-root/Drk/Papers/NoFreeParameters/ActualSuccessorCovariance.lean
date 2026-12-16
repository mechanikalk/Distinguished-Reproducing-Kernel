import Drk.Papers.NoFreeParameters.RecursivePhaseWitness
import Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion

/-!
Calculated unitary covariance of the existing whole-state successor.

One coordinate transformation transports the internal kernel, determinant
phase, anchor and every indexed section. Companion uniqueness supplies its
covariance; the regenerated return then gives covariance of all four fields
of the actual successor and of its recursive history. No successor covariance
or presentation-transport formula is supplied as a hypothesis.

These are calculations in the constructed C2 carrier, for both kernel signs.
They do not identify every solution of the complete DRK datum with this
construction or supply an arbitrary-dimensional phase-sensitive successor.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualSuccessorCovariance

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor CarriedAnchorFrame
open KernelJetCarrier KernelSectionTransport CommutatorSelection IntrinsicGeneratorRecursion
open RecursivePhaseWitness FinitePhaseObstruction

private theorem unitary_normSq (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (z : Vec) :
    ∑ i, Complex.normSq ((U.mulVec z) i) = ∑ i, Complex.normSq (z i) := by
  have hov : overlap (U.mulVec z) (U.mulVec z) = overlap z z := by
    simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
      overlap_adjoint U.conjTranspose z (U.mulVec z)
  have h := congrArg Complex.re hov
  simpa [overlap, Fin.sum_univ_two, Complex.mul_re, Complex.star_def,
    Complex.normSq_apply] using h

/-- The transported determinant and anchor regenerate the transported companion. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.companion_unitary_covariance
theorem companion_unitary_covariance (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (δ : ℂ) (u : Vec)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    companion (U.det * δ) (U.mulVec u) = U.mulVec (companion δ u) := by
  have hnorm : ∑ i, Complex.normSq ((U.mulVec u) i) = 1 := by
    rw [unitary_normSq U hU, hu]
  have horth : ∑ i, star ((U.mulVec u) i) * (U.mulVec (companion δ u)) i = 0 := by
    have hov : overlap (U.mulVec (companion δ u)) (U.mulVec u) =
        overlap (companion δ u) u := by
      simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
        overlap_adjoint U.conjTranspose (companion δ u) (U.mulVec u)
    have hz : overlap (companion δ u) u = 0 := by
      simpa [overlap, mul_comm] using companion_orthogonal δ u
    simpa [overlap, mul_comm] using hov.trans hz
  have hframe : (!![(U.mulVec u) 0, (U.mulVec (companion δ u)) 0;
      (U.mulVec u) 1, (U.mulVec (companion δ u)) 1]) = U * frame δ u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : (!![(U.mulVec u) 0, (U.mulVec (companion δ u)) 0;
      (U.mulVec u) 1, (U.mulVec (companion δ u)) 1]).det = U.det * δ := by
    rw [hframe, Matrix.det_mul, frame_det δ hu]
  exact (companion_unique (U.det * δ) hnorm horth hdet).symm

/-- The same carried construction gives the conjugated return without a matrix-form input. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.sharedReturn_covariance
theorem sharedReturn_covariance (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (δ : ℂ) (u : Vec)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    sharedReturn (U.det * δ) (U.mulVec u) =
      U * sharedReturn δ u * U.conjTranspose := by
  change tangentGenerator (U.mulVec u) (companion (U.det * δ) (U.mulVec u)) = _
  rw [companion_unitary_covariance U hU δ u hu, tangentGenerator_covariance U hU]
  rfl

/-- Transport every field of the same whole state with one geometric symmetry. -/
-- Review role: SUPPORT | ActualSuccessorCovariance.transportState
def transportState (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (s : State compact Index) : State compact Index where
  kernelIn := fun z w => s.kernelIn (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w)
  phase := U.det * s.phase
  direction := U.mulVec s.direction
  content := fun i => sectionTransport compact U (s.content i)

private theorem state_ext {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hu : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hu
  cases hc
  rfl

private theorem sectionTransport_comp (compact : Bool)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (f : sectionSpan compact) :
    sectionTransport compact A (sectionTransport compact B f) =
      sectionTransport compact (A * B) f := by
  apply Subtype.ext
  funext z
  change (f : Section) (B.conjTranspose.mulVec (A.conjTranspose.mulVec z)) =
    (f : Section) ((A * B).conjTranspose.mulVec z)
  rw [conjTranspose_mul, mulVec_mulVec]

/-- Exact internal-kernel carriage and the unit frame survive the calculated transport. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.transportState_admitted
theorem transportState_admitted (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    GluedAdmitted compact Index (transportState compact Index U s) := by
  refine ⟨?_, ?_, ?_⟩
  · funext z w
    change s.kernelIn _ _ = _
    rw [hs.1]
    exact kernel_unitary_invariant compact 3 U.conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU) z w
  · change ‖U.det * s.phase‖ = 1
    rw [norm_mul, PhaseResponseSelection.unitary_det_norm U hU, hs.2.1, one_mul]
  · change ∑ i, Complex.normSq ((U.mulVec s.direction) i) = 1
    rw [unitary_normSq U hU, hs.2.2]

/-- All fields of the actual state-generated successor obey the same covariance. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.glued_successor_covariance
theorem glued_successor_covariance (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (gluedProposal compact Index).successor (transportState compact Index U s) =
      transportState compact Index U ((gluedProposal compact Index).successor s) := by
  let Q := sharedReturn s.phase s.direction
  let Q' := sharedReturn (U.det * s.phase) (U.mulVec s.direction)
  have hq : Q' = U * Q * U.conjTranspose :=
    sharedReturn_covariance U hU s.phase s.direction hs.2.2
  have hleft : U.conjTranspose * Q' = Q * U.conjTranspose := by
    rw [hq]
    calc
      _ = (U.conjTranspose * U) * Q * U.conjTranspose := by noncomm_ring
      _ = Q * U.conjTranspose := by rw [hU, one_mul]
  have hright : Q' * U = U * Q := by
    rw [hq]
    calc
      _ = U * Q * (U.conjTranspose * U) := by noncomm_ring
      _ = U * Q := by rw [hU, mul_one]
  apply state_ext
  · funext z w
    change s.kernelIn (U.conjTranspose.mulVec (Q'.mulVec z))
      (U.conjTranspose.mulVec (Q'.mulVec w)) =
        s.kernelIn (Q.mulVec (U.conjTranspose.mulVec z))
          (Q.mulVec (U.conjTranspose.mulVec w))
    simp only [mulVec_mulVec, hleft]
  · rfl
  · change Q'.mulVec (U.mulVec s.direction) = U.mulVec (Q.mulVec s.direction)
    simp only [mulVec_mulVec, hright]
  · funext i
    change sectionTransport compact Q' (sectionTransport compact U (s.content i)) =
      sectionTransport compact U (sectionTransport compact Q (s.content i))
    rw [sectionTransport_comp, sectionTransport_comp, hright]

/-- The pair-valued output has the maintained K and the transported actual whole successor. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.glued_action_covariance
theorem glued_action_covariance (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (gluedProposal compact Index).action (transportState compact Index U s) =
      some (kernel compact 3,
        transportState compact Index U ((gluedProposal compact Index).successor s)) := by
  have hout := (DRK.RecursiveResponse.produced_transition (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index)
    (transportState_admitted compact Index U hU hs)).2.1
  rw [glued_successor_covariance compact Index U hU hs] at hout
  exact hout

/-- Covariance holds along every actual recursive event, using the same action and branch. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.glued_iterate_covariance
theorem glued_iterate_covariance (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (m : ℕ) :
    ((gluedProposal compact Index).successor^[m]) (transportState compact Index U s) =
      transportState compact Index U (((gluedProposal compact Index).successor^[m]) s) :=
  successor_iterate_covariance (gluedProposal compact Index) (gluedDomain compact Index)
    (glued_branch compact Index) (transportState compact Index U)
    (fun _ ht => glued_successor_covariance compact Index U hU ht) hs m

/-- Anchor-fixing transport changes the seed's carried determinant phase and
preserves its whole half-axis packet, including every retained section. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.transportState_phaseSeed
theorem transportState_phaseSeed (compact : Bool)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hfix : U.mulVec (![1, 0] : Vec) = ![1, 0]) (δ : ℂ) :
    transportState compact Unit U (phaseSeed compact δ) = phaseSeed compact (U.det * δ) := by
  have he : (![1 / 2, 0] : Vec) = (1 / 2 : ℂ) • (![1, 0] : Vec) := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  have hlabel : U.mulVec (![1 / 2, 0] : Vec) = ![1 / 2, 0] := by
    rw [he, Matrix.mulVec_smul, hfix]
  apply state_ext
  · funext z w
    change kernel compact 3 (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w) =
      kernel compact 3 z w
    exact kernel_unitary_invariant compact 3 U.conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU) z w
  · rfl
  · exact hfix
  · funext i
    apply Subtype.ext
    change pullback U (kernelSection compact 3 (![1 / 2, 0] : Vec)) =
      kernelSection compact 3 (![1 / 2, 0] : Vec)
    rw [pullback_section, hlabel]

/-- Presentation transport of the actual recursively produced section is
calculated from whole-state covariance, with the scalar multiplier equal to one. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.producedAfter_covariant
theorem producedAfter_covariant (compact : Bool) (m : ℕ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hfix : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (z : Vec) :
    producedAfter compact m (U.det * δ) z =
      producedAfter compact m δ (U.conjTranspose.mulVec z) := by
  have hs : GluedAdmitted compact Unit (phaseSeed compact δ) :=
    PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
      (fun _ => (1 / 2 : ℂ))
  have hhistory := glued_iterate_covariance compact Unit U hU hs m
  rw [transportState_phaseSeed compact U hU hfix δ] at hhistory
  have hc := congrArg (fun s : State compact Unit => (s.content () : Section) z) hhistory
  exact hc

private theorem coordinateAnchor_zero :
    SymmetricCandidateStates.coordinateAnchor (0 : Fin 2) = (![1, 0] : Vec) := by
  ext i
  fin_cases i <;> simp [SymmetricCandidateStates.coordinateAnchor]

/-- The covariance input of the finite phase obstruction is now an output of
the actual constructed successor for every event of its recursive history. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.producedAfter_weighted_phase_covariant
theorem producedAfter_weighted_phase_covariant (compact : Bool) (m : ℕ) :
    WeightedPhaseCovariant (0 : Fin 2) (producedAfter compact m) := by
  intro U hU hfix δ hδ
  refine ⟨1, ?_⟩
  intro z
  have hfix' : U.mulVec (![1, 0] : Vec) = ![1, 0] := by
    simpa only [coordinateAnchor_zero] using hfix
  simpa only [one_mul] using producedAfter_covariant compact m U hU hfix' δ hδ z

/-- This construction supplies both finite-obstruction inputs for the SAME
first produced section: calculated covariance and a calculated nonzero witness. -/
-- Review role: BRIDGE | ActualSuccessorCovariance.actual_phase_obstruction_inputs
theorem actual_phase_obstruction_inputs (compact : Bool) :
    WeightedPhaseCovariant (0 : Fin 2) (producedAfter compact 1) ∧
      phaseWitness (producedAfter compact 1) (-1) 1 ![0, (1 / 2 : ℂ)] ≠ 0 := by
  refine ⟨producedAfter_weighted_phase_covariant compact 1, ?_⟩
  rw [one_event_phase_witness]
  cases compact <;> norm_num

end Drk.FPL.ActualSuccessorCovariance
