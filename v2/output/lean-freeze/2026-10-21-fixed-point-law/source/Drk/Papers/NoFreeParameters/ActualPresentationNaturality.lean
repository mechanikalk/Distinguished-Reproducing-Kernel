import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

/-!
Actual evaluated naturality supplied by the complete reproductive construction.

The matrix readout is computed from the produced state's own anchor and frame
phase. Generator regeneration identifies it with the entering state's return;
there is no externally supplied label action F or G. The full specification
transports every output field, and a symmetry fixing the whole input therefore
supplies same-input, same-family stage identities. Those identities persist at
every recursive event. For the symmetric phase seed the whole-state fixedness
is calculated from unitary transport, determinant one, and anchor fixedness.

These are suppliers for the implemented two-dimensional CH2/CP2 construction.
They do not identify a continuous exponential parameter with successive
reproductive events or with arbitrary abstract presentation families.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualPresentationNaturality

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor
open GeneratedSectionPresentations ActualSuccessorCovariance
open ReproductiveSpecificationSymmetry RecursivePhaseWitness

/-- Read the regenerated matrix from the actual produced whole state. -/
-- Review role: SUPPORT | ActualPresentationNaturality.generatorReadout
def generatorReadout {compact : Bool} {Index : Type*}
    (y : Kernel × State compact Index) : Matrix (Fin 2) (Fin 2) ℂ :=
  stateGenerator y.2

/-- Every evaluated input expansion regenerates the same entering return. -/
-- Review role: BRIDGE | ActualPresentationNaturality.generatorReadout_value
theorem generatorReadout_value {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p : Presentation s) (j : ℕ) :
    generatorReadout ((presentations compact Index).value s p j) = stateGenerator s := by
  change stateGenerator (value s p).2 = _
  rw [value_eq_actual_output]
  exact glued_generator compact Index hs

/-- The reconstructed generator uses the transported carried frame itself. -/
-- Review role: BRIDGE | ActualPresentationNaturality.stateGenerator_transport
theorem stateGenerator_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    stateGenerator (transportState compact Index U s) =
      U * stateGenerator s * U.conjTranspose :=
  sharedReturn_covariance U hU s.phase s.direction hs.2.2

/-- Re-evaluating any allowed expansion of the transported complete input
supplies the conjugate readout; neither label-map covariance nor an assumed
readout law is an input. -/
-- Review role: BRIDGE | ActualPresentationNaturality.evaluated_generator_transport
theorem evaluated_generator_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p : Presentation s) (q : Presentation (transportState compact Index U s)) (j : ℕ) :
    generatorReadout ((presentations compact Index).value
        (transportState compact Index U s) q j) =
      U * generatorReadout ((presentations compact Index).value s p j) * U.conjTranspose := by
  rw [generatorReadout_value (transportState_admitted compact Index U hU hs),
    generatorReadout_value hs]
  exact stateGenerator_transport U hU hs

/-- Full input fixedness gives evaluated naturality within the SAME allowed
presentation family, including the returned kernel and every output field. -/
-- Review role: BRIDGE | ActualPresentationNaturality.same_state_values_transport
theorem same_state_values_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hfix : transportState compact Index U s = s) (p q : Presentation s) (j : ℕ) :
    (presentations compact Index).value s p j =
      transportOutput U ((presentations compact Index).value s q j) := by
  change value s p = transportOutput U (value s q)
  have heq := output_unique (presentation_satisfies_specification hs p)
    (presentation_satisfies_specification hs q)
  exact heq.trans (output_fixed_of_specification U hU
    (presentation_satisfies_specification hs q) hfix).symm

/-- The matrix-stage identity is now calculated for two presentations of the
same input, exactly in the orientation consumed by the limit-symmetry bridge. -/
-- Review role: BRIDGE | ActualPresentationNaturality.same_state_generator_stage
theorem same_state_generator_stage {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hfix : transportState compact Index U s = s) (p q : Presentation s) (j : ℕ) :
    generatorReadout ((presentations compact Index).value s p j) =
      U * generatorReadout ((presentations compact Index).value s q j) * U.conjTranspose := by
  rw [generatorReadout_value hs, generatorReadout_value hs]
  simpa only [hfix] using stateGenerator_transport U hU hs

private theorem state_ext {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hd : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hd
  cases hc
  rfl

/-- Every indexed axial section and the carried phase transform together.
The coefficients and the index set are unrestricted. -/
-- Review role: BRIDGE | ActualPresentationNaturality.phaseAxisCandidate_transport
theorem phaseAxisCandidate_transport (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (r : Index → ℂ) :
    transportState compact Index U (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) =
      PhaseSectionCalculation.phaseAxisCandidate compact Index (U.det * δ) r := by
  apply state_ext
  · funext z w
    change KernelJetCarrier.kernel compact 3 (U.conjTranspose.mulVec z)
      (U.conjTranspose.mulVec w) = KernelJetCarrier.kernel compact 3 z w
    exact KernelSectionTransport.kernel_unitary_invariant compact 3 U.conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU) z w
  · rfl
  · exact hanchor
  · funext i
    apply Subtype.ext
    change KernelSectionTransport.pullback U
      (KernelJetCarrier.kernelSection compact 3 (![r i, 0] : Vec)) =
      KernelJetCarrier.kernelSection compact 3 (![r i, 0] : Vec)
    have he : (![r i, 0] : Vec) = r i • (![1, 0] : Vec) := by
      ext k
      fin_cases k <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [KernelSectionTransport.pullback_section, he, mulVec_smul, hanchor]

/-- Exact input fixedness is supplied for arbitrary indexed symmetric packets,
including every point of their determinant-phase variation. -/
-- Review role: BRIDGE | ActualPresentationNaturality.phaseAxisCandidate_fixed
theorem phaseAxisCandidate_fixed (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (r : Index → ℂ) :
    transportState compact Index U (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) =
      PhaseSectionCalculation.phaseAxisCandidate compact Index δ r := by
  rw [phaseAxisCandidate_transport compact Index U hU hanchor, hdet, one_mul]

/-- Arbitrary indexed axial presentations give the actual conjugation identity
at every evaluation stage, with their full-input fixedness discharged. -/
-- Review role: BRIDGE | ActualPresentationNaturality.phaseAxisCandidate_generator_stage
theorem phaseAxisCandidate_generator_stage (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ)
    (p q : Presentation (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r)) (j : ℕ) :
    generatorReadout ((presentations compact Index).value
        (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) p j) =
      U * generatorReadout ((presentations compact Index).value
        (PhaseSectionCalculation.phaseAxisCandidate compact Index δ r) q j) * U.conjTranspose := by
  exact same_state_generator_stage U hU
    (PhaseSectionCalculation.phaseAxisCandidate_admitted compact Index δ hδ r)
    (phaseAxisCandidate_fixed compact Index U hU hdet hanchor δ r) p q j

/-- For the full symmetric seed packet the fixed-input obligation follows
from the ordinary special-unitary anchor stabilizer; no content field is omitted. -/
-- Review role: BRIDGE | ActualPresentationNaturality.phaseSeed_fixed
theorem phaseSeed_fixed (compact : Bool)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0]) (δ : ℂ) :
    transportState compact Unit U (phaseSeed compact δ) = phaseSeed compact δ := by
  rw [transportState_phaseSeed compact U hU hanchor, hdet, one_mul]

/-- Actual one-anchor evaluations supply the same-family stage identity with
only the seed's unit phase and its calculated geometric stabilizer. -/
-- Review role: BRIDGE | ActualPresentationNaturality.phaseSeed_generator_stage
theorem phaseSeed_generator_stage (compact : Bool)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (p q : Presentation (phaseSeed compact δ)) (j : ℕ) :
    generatorReadout ((presentations compact Unit).value (phaseSeed compact δ) p j) =
      U * generatorReadout ((presentations compact Unit).value (phaseSeed compact δ) q j) *
        U.conjTranspose := by
  exact same_state_generator_stage U hU
    (PhaseSectionCalculation.phaseAxisCandidate_admitted compact Unit δ hδ
      (fun _ => (1 / 2 : ℂ)))
    (phaseSeed_fixed compact U hU hdet hanchor δ) p q j

/-- Regeneration at each admitted event identifies the matrix read from any
future whole state with the initial carried generator. -/
-- Review role: BRIDGE | ActualPresentationNaturality.generatorReadout_orbit
theorem generatorReadout_orbit {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (r : ℕ) :
    stateGenerator (((gluedProposal compact Index).successor^[r]) s) = stateGenerator s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', glued_actual_successor]
    have hadm := DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs r
    change GluedAdmitted compact Index (((gluedProposal compact Index).successor^[r]) s) at hadm
    rw [glued_generator compact Index hadm, ih]

/-- The same-input supplier persists through the full reproductive history;
renewal and specification covariance discharge the future-state obligations. -/
-- Review role: BRIDGE | ActualPresentationNaturality.recursive_generator_stage
theorem recursive_generator_stage {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hfix : transportState compact Index U s = s) (r : ℕ)
    (p q : Presentation (((gluedProposal compact Index).successor^[r]) s)) (j : ℕ) :
    generatorReadout ((presentations compact Index).value
        (((gluedProposal compact Index).successor^[r]) s) p j) =
      U * generatorReadout ((presentations compact Index).value
        (((gluedProposal compact Index).successor^[r]) s) q j) * U.conjTranspose := by
  have hadm := DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs r
  have hhistory := history_covariant_of_specification U hU hs r
  rw [hfix] at hhistory
  exact same_state_generator_stage U hU hadm hhistory.symm p q j

end Drk.FPL.ActualPresentationNaturality
