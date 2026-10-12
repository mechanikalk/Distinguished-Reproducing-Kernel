import Drk.Papers.NoFreeParameters.CarriedFrameEquivalence

/-!
The exact full-input isotropy of the implemented carried C2 construction.

The retained unit anchor and unit determinant phase already calculate an
entire unitary frame. Consequently a unitary coordinate change fixing the
complete input is the identity, regardless of its kernel or indexed content.
The result concerns the explicitly implemented unitary transport, not every
possible automorphism of an abstract DRK datum. It does not infer a field,
dimension, primitive boundary line, or boundary-response exhaustion.

In particular, invariance under this full-input stabilizer imposes no further
restriction on a response subspace. Kernel-only or anchor-only stabilizers
can be larger, but they are not the stabilizer calculated here. The same
identity stabilizer persists at every admitted recursive event.
-/

noncomputable section

namespace Drk.FPL.ActualInputIsotropy

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualSuccessorCovariance CarriedFrameEquivalence RecursivePhaseWitness

variable {compact : Bool} {Index : Type*}

/-- The identity transports every field, including all indexed sections, identically. -/
-- Review role: SUPPORT | ActualInputIsotropy.transportState_one
theorem transportState_one (s : State compact Index) :
    transportState compact Index 1 s = s := by
  cases s
  simp [transportState, sectionTransport, KernelSectionTransport.pullback]

/-- The anchor and carried phase alone make the unitary full-input stabilizer trivial.
No admission condition on the kernel or section content is needed. -/
-- Review role: MAIN | ActualInputIsotropy.eq_one_of_transportState_fixed
theorem eq_one_of_transportState_fixed
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : ValidFrame s)
    (hfix : transportState compact Index U s = s) : U = 1 := by
  have hphase : U.det * s.phase = s.phase :=
    congrArg (fun t : State compact Index => t.phase) hfix
  have hanchor : U.mulVec s.direction = s.direction :=
    congrArg (fun t : State compact Index => t.direction) hfix
  exact (coordinateChange_unique hs.1 hs.2 U hU hanchor hphase).trans
    (coordinateChange_self hs.1 hs.2)

/-- Exact equality describes the stabilizer of the complete carried input. -/
-- Review role: MAIN | ActualInputIsotropy.transportState_fixed_iff
theorem transportState_fixed_iff
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : ValidFrame s) :
    transportState compact Index U s = s ↔ U = 1 := by
  constructor
  · exact eq_one_of_transportState_fixed U hU hs
  · rintro rfl
    exact transportState_one s

/-- The retained half-axis sections do not enlarge the full phase-seed stabilizer. -/
-- Review role: BRIDGE | ActualInputIsotropy.phaseSeed_fixed_iff
theorem phaseSeed_fixed_iff (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) :
    transportState compact Unit U (phaseSeed compact δ) = phaseSeed compact δ ↔
      U = 1 := by
  apply transportState_fixed_iff U hU
  exact (PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
    (fun _ => (1 / 2 : ℂ))).2

/-- Renewal of admission leaves the exact full-input stabilizer trivial at
each event, including events with a vanishing section phase witness. -/
-- Review role: BRIDGE | ActualInputIsotropy.iterate_fixed_iff
theorem iterate_fixed_iff
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (m : ℕ) :
    transportState compact Index U (((gluedProposal compact Index).successor^[m]) s) =
      ((gluedProposal compact Index).successor^[m]) s ↔ U = 1 := by
  have hm : GluedAdmitted compact Index
      (((gluedProposal compact Index).successor^[m]) s) :=
    DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs m
  exact transportState_fixed_iff U hU hm.2

/-- Fixing any one recursive state is equivalent to fixing the entering state
for this implemented unitary action. -/
-- Review role: BRIDGE | ActualInputIsotropy.iterate_fixed_iff_initial_fixed
theorem iterate_fixed_iff_initial_fixed
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (m : ℕ) :
    transportState compact Index U (((gluedProposal compact Index).successor^[m]) s) =
      ((gluedProposal compact Index).successor^[m]) s ↔
      transportState compact Index U s = s :=
  (iterate_fixed_iff U hU hs m).trans (transportState_fixed_iff U hU hs.2).symm

/-- Every actual phase-seed event has the identity as its full-input stabilizer. -/
-- Review role: BRIDGE | ActualInputIsotropy.phaseSeed_iterate_fixed_iff
theorem phaseSeed_iterate_fixed_iff (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) (m : ℕ) :
    transportState compact Unit U
        (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ)) =
      ((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ) ↔ U = 1 :=
  iterate_fixed_iff U hU
    (PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
      (fun _ => (1 / 2 : ℂ))) m

end Drk.FPL.ActualInputIsotropy
