import Drk.Papers.Logicality.Core

/-! A readout of the SAME complete constructed datum into existing DRK notation.
There is no reverse constructor from an arbitrary ClosureProposal/AdmittedDomain
and no permission to turn a weak structural example into a Logicality datum. -/

noncomputable section
namespace Drk.Logicality.Datum

open Drk.FPL.IntrinsicPhaseSuccessor
variable (D : Datum)

def drkDomain : D.proposal.AdmittedDomain := gluedDomain D.compact D.Index

theorem drk_branch : D.drkDomain.ReproductiveBranch := glued_branch D.compact D.Index

theorem admissible_iff_drk (s : D.State) :
    D.Admissible s ↔ D.drkDomain.admitted s := D.admissible_iff s

theorem event_iff_drk (s t : D.State) :
    D.Event s t ↔ D.drkDomain.Transition s t := by
  rw [event_iff_exact_action, admissible_iff_drk, admissible_iff_drk]
  rfl

theorem reproduces_iff_drk (s : D.State) :
    D.Reproduces s ↔ D.drkDomain.Reproduces s := by
  simp only [Reproduces, DRK.ClosureProposal.AdmittedDomain.Reproduces, event_iff_drk]

/-- The complete specification's domain is exactly its actually produced image. -/
-- Review role: BRIDGE | Logicality.Datum.admitted_image_eq
theorem admitted_image_eq :
    D.successor '' {s | D.Admissible s} = {s | D.Admissible s} := by
  simpa only [admissible_iff_drk] using
    DRK.RecursiveResponse.admitted_image_eq D.proposal D.drkDomain D.drk_branch

end Drk.Logicality.Datum
