import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor
import Drk.Papers.DistinguishedReproducingKernel.History

/-! Regeneration of the carried generator along each admitted history. -/
noncomputable section
namespace Drk.FPL.ActualPresentationNaturality
open GlobalReturnSuccessor IntrinsicPhaseSuccessor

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

end Drk.FPL.ActualPresentationNaturality
