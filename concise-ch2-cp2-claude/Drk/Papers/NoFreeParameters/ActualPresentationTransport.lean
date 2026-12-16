import Drk.Papers.NoFreeParameters.ActualPresentationNaturality
import Drk.Papers.NoFreeParameters.ActualStateTopology
import Drk.Papers.NoFreeParameters.SectionPresentationTransport
import Drk.Papers.NoFreeParameters.SymmetricGeneratorConnections

/-!
Reversible reindexing in the actual whole-state presentation family.

Every indexed expansion keeps its coefficients while its labels move by U;
U-adjoint provides the inverse. For a symmetric axial packet, full-input
fixedness turns this into a bijection of presentations of the SAME input.
The evaluated generator is recomputed from the transported carried anchor and
phase, so its intertwining equation is calculated, not supplied. Its stage
identity then passes through Realizes to the actual output matrix readout.

The reindexing machinery reused here works in arbitrary dimension. The carried
companion and the whole reproductive construction used by these endpoints are
the implemented Fin 2 CH2/CP2 construction, for both kernel signs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualPresentationTransport

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open GeneratedSectionPresentations ActualSuccessorCovariance
open ActualPresentationNaturality PhaseSectionCalculation
open scoped ActualStateTopology

/-- Apply the arbitrary-dimensional expansion equivalence to every actual
content field; inverse transport uses U-adjoint and retains every coefficient. -/
-- Review role: BRIDGE | ActualPresentationTransport.presentationEquiv
def presentationEquiv {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (s : State compact Index) :
    Presentation s ≃ Presentation (transportState compact Index U s) :=
  Equiv.piCongrRight fun i =>
    SectionPresentationTransport.expansionEquiv compact 3 U hU (s.content i)

/-- The actual presentation equivalence performs exactly the existing label
reindexing, with no change to coefficients or expansion choice. -/
-- Review role: BRIDGE | ActualPresentationTransport.presentationEquiv_coefficients
theorem presentationEquiv_coefficients {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (s : State compact Index) (p : Presentation s) (i : Index) :
    ((presentationEquiv U hU s p) i).val = (p i).val.mapDomain U.mulVec := rfl

/-- The inverse acts on the finite coefficients by U-adjoint, rather than
choosing another expansion of the original section. -/
-- Review role: BRIDGE | ActualPresentationTransport.presentationEquiv_inverse_coefficients
theorem presentationEquiv_inverse_coefficients {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (s : State compact Index) (q : Presentation (transportState compact Index U s))
    (i : Index) :
    (((presentationEquiv U hU s).symm q) i).val =
      (q i).val.mapDomain U.conjTranspose.mulVec := rfl

/-- Full-input fixedness yields an equivalence within the same allowed family,
not a comparison with a separately chosen presentation interface. -/
-- Review role: BRIDGE | ActualPresentationTransport.fixedPresentationEquiv
def fixedPresentationEquiv {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (s : State compact Index) (hfix : transportState compact Index U s = s) :
    Presentation s ≃ Presentation s :=
  (presentationEquiv U hU s).trans (Equiv.cast (congrArg Presentation hfix))

/-- Reconstructing the companion from the transported anchor and phase supplies
G U = U F. There is no freely specified second displacement or matrix G. -/
-- Review role: BRIDGE | ActualPresentationTransport.stateGenerator_intertwines
theorem stateGenerator_intertwines {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    stateGenerator (transportState compact Index U s) * U = U * stateGenerator s := by
  rw [stateGenerator_transport U hU hs]
  calc
    _ = U * stateGenerator s * (U.conjTranspose * U) := by noncomm_ring
    _ = U * stateGenerator s := by rw [hU, mul_one]

/-- An explicit reindexed presentation of the same symmetric input supplies
the calculated matrix identity at every stage. -/
-- Review role: BRIDGE | ActualPresentationTransport.phaseAxisCandidate_reindexed_stage
theorem phaseAxisCandidate_reindexed_stage (compact : Bool) (Index : Type*)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ)
    (p : Presentation (phaseAxisCandidate compact Index δ r)) (j : ℕ) :
    let s := phaseAxisCandidate compact Index δ r
    let q := fixedPresentationEquiv U hU s
      (phaseAxisCandidate_fixed compact Index U hU hdet hanchor δ r) p
    generatorReadout ((presentations compact Index).value s q j) =
      U * generatorReadout ((presentations compact Index).value s p j) * U.conjTranspose := by
  exact phaseAxisCandidate_generator_stage compact Index U hU hdet hanchor δ hδ r _ p j

/-- Any proposal realizing these calculated whole-state presentations inherits
the reindexed stage identity in its actual output. Continuity of the matrix
readout is supplied by the full-field state topology, not assumed separately. -/
-- Review role: BRIDGE | ActualPresentationTransport.phaseAxisCandidate_realized_readout_fixed
theorem phaseAxisCandidate_realized_readout_fixed (compact : Bool) (Index : Type*)
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hanchor : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ)
    {output : Kernel × State compact Index}
    (hout : P.action (phaseAxisCandidate compact Index δ r) = some output) :
    U * generatorReadout output * U.conjTranspose = generatorReadout output := by
  let s := phaseAxisCandidate compact Index δ r
  obtain ⟨p⟩ := (presentations compact Index).nonempty s
  let q := fixedPresentationEquiv U hU s
    (phaseAxisCandidate_fixed compact Index U hU hdet hanchor δ r) p
  apply SymmetricGeneratorConnections.readout_fixed_of_presentation_transport
    (presentations compact Index) atTop P hreal hout generatorReadout
    (ActualStateTopology.continuous_stateGenerator.comp continuous_snd) U q p
  exact Filter.Eventually.of_forall
    (phaseAxisCandidate_reindexed_stage compact Index U hU hdet hanchor δ hδ r p)

end Drk.FPL.ActualPresentationTransport
