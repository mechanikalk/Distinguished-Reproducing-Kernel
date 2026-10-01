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

-- Generic recursion now works on Nat, without normed or vector-space instances.
example (n : Nat) :
    stationaryProposal.action (RecursiveResponse.orbit stationaryProposal n 2) =
      some (stationaryProposal.kernel, RecursiveResponse.orbit stationaryProposal (n + 1) 2) :=
  RecursiveResponse.orbit_output stationaryProposal stationaryDomain stationaryBranch rfl n

-- Defined action, internal carriage and predecessors do not by themselves
-- imply forward exact reproduction. At content 1 the kernel drifts to 2.
private def driftingProposal : ClosureProposal Nat (Nat × Nat) where
  kernel := 1
  kernel_ne_zero := by decide
  properlyCarries := fun k s => s.1 = k ∧ 0 < s.2
  action := fun s => if s.2 = 1 then some (2, s) else some (1, (1, s.2 - 1))

private def driftingDomain : driftingProposal.AdmittedDomain where
  admitted := fun s => s.1 = 1 ∧ 0 < s.2
  wellDefined := by
    intro s _
    by_cases hs : s.2 = 1 <;> simp [ClosureProposal.WellDefined, driftingProposal, hs]
  carries := fun hs => hs
  prior := by
    rintro ⟨k, n⟩ ⟨hk, hn⟩
    change k = 1 at hk
    subst k
    refine ⟨(1, n + 1), ⟨rfl, by omega⟩, ?_⟩
    have h : n + 1 ≠ 1 := by omega
    change (if n + 1 = 1 then some (2, (1, n + 1))
      else some (1, (1, n + 1 - 1))) = some (1, (1, n))
    rw [if_neg h, Nat.add_sub_cancel]

example : ¬ driftingDomain.ReproductiveBranch := by
  intro B
  obtain ⟨t, ht⟩ := B.continues (s := (1, 1)) ⟨rfl, by decide⟩
  exact driftingDomain.kernel_drift_excludes_transition (by rfl) (by decide) ht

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

#print axioms Drk.DRK.ClosureProposal.exactReturn_wellDefined
#print axioms Drk.DRK.ClosureProposal.exactReturn_output_unique
#print axioms Drk.DRK.ClosureProposal.recursiveClosure_iff
