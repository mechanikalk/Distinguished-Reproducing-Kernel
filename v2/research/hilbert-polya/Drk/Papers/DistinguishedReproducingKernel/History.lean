import Drk.Papers.DistinguishedReproducingKernel.Closure
import Mathlib.Logic.Function.Iterate

/-! Actual repeated return, renewed admission, and the exact output along
the history. Retained definitions and proofs are unchanged. -/

namespace Drk.DRK.RecursiveResponse

universe u v
variable {Kernel : Type u} {State : Type v} [Zero Kernel] [Zero State]

/-- Actual repeated produced-state update, with the maintained proposal fixed. -/
-- Review role: MAIN | History.orbit
def orbit (P : ClosureProposal Kernel State) (n : ℕ) (s : State) : State :=
  (P.successor)^[n] s

/-- Forward reproduction supplies the actual output and renewed admission together. -/
-- Review role: SUPPORT | History.produced_transition
theorem produced_transition (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : State} (hs : D.admitted s) :
    D.Transition s (P.successor s) := by
  obtain ⟨t, ht⟩ := B.continues hs
  rw [D.successor_of_transition ht]
  exact ht

-- Review role: MAIN | History.orbit_admitted
theorem orbit_admitted (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : State} (hs : D.admitted s) (n : ℕ) :
    D.admitted (orbit P n s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [orbit, Function.iterate_succ_apply']
    exact (produced_transition P D B ih).2.2

/-- Every recursive event returns the same K and its actual next state. -/
-- Review role: MAIN | History.orbit_output
theorem orbit_output (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : State} (hs : D.admitted s) (n : ℕ) :
    P.action (orbit P n s) = some (P.kernel, orbit P (n + 1) s) := by
  have h : P.action (orbit P n s) = some (P.kernel, P.successor (orbit P n s)) :=
    (produced_transition P D B (orbit_admitted P D B hs n)).2.1
  simpa only [orbit, Function.iterate_succ_apply'] using h

end Drk.DRK.RecursiveResponse
