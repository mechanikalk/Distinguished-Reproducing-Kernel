import Drk

/-!
A structural countermodel to inferring strict state growth from DRK §3 alone.
This is NOT a kernel-generated analytic realization or a counterexample to
FPL C1–C6: intrinsic generation and the other FPL clauses are not modeled here.
Neither an absorber space nor C7 is introduced into the DRK foundation.
-/

namespace Drk.Checks
open Drk.DRK

def stationaryProposal : ClosureProposal Nat Nat where
  kernel := 1
  kernel_ne_zero := by decide
  properlyCarries := fun k s => k < s
  action := fun s => some (1, s)

def stationaryDomain : stationaryProposal.AdmittedDomain where
  admitted := fun s => s = 2
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := by
    intro s hs
    subst s
    change 1 < (2 : Nat)
    decide
  prior := fun hs => ⟨_, hs, rfl⟩

def stationaryBranch : stationaryDomain.ReproductiveBranch where
  nonempty := ⟨2, rfl⟩
  continues := fun hs => ⟨_, hs, rfl, hs⟩

example : stationaryDomain.Transition 2 2 ∧ ¬ (2 < (2 : Nat)) :=
  ⟨⟨rfl, rfl, rfl⟩, by decide⟩

example (m n : Nat) :
    ∃ p t, stationaryDomain.Chain m p 2 ∧ stationaryDomain.Chain n 2 t :=
  stationaryDomain.finite_prior_and_further_closure stationaryBranch m n rfl

example : ¬ stationaryDomain.Transition 2 1 := by
  apply stationaryDomain.output_without_proper_carriage_excludes_transition
  change ¬ (1 < (1 : Nat))
  decide

end Drk.Checks

#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.kernel_drift_excludes_transition
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.reproduces_iff_output_admitted
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.transition_carries_both
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.output_without_proper_carriage_excludes_transition
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.transition_output_unique
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.Chain.start_admitted
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.Chain.end_admitted
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.Chain.snoc
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.finite_predecessors
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.finite_successors
#print axioms Drk.DRK.ClosureProposal.AdmittedDomain.finite_prior_and_further_closure
