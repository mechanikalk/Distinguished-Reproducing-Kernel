-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.Closure
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Image

/-! DRK §3: finite prior and further closure, conditional on a branch. -/

namespace Drk.DRK.ClosureProposal.AdmittedDomain

universe u v
variable {Kernel : Type u} {State : Type v} [Zero Kernel]
variable {P : ClosureProposal Kernel State} (D : P.AdmittedDomain)

/-- Every vertex is admitted; every edge is exact return of the same kernel. -/
-- Review role: SUPPORT | History.Chain
inductive Chain : Nat → State → State → Prop where
  | nil {s} : D.admitted s → Chain 0 s s
  | cons {n s t u} : D.Transition s t → Chain n t u → Chain (n + 1) s u

-- Review role: SUPPORT | History.Chain.start_admitted
theorem Chain.start_admitted {n s t} (h : D.Chain n s t) : D.admitted s := by
  cases h with
  | nil hs => exact hs
  | cons hs _ => exact hs.1

-- Review role: SUPPORT | History.Chain.end_admitted
theorem Chain.end_admitted {n s t} (h : D.Chain n s t) : D.admitted t := by
  induction h with
  | nil hs => exact hs
  | cons _ _ ih => exact ih

-- Review role: SUPPORT | History.Chain.snoc
theorem Chain.snoc {n s t u} (h : D.Chain n s t) (ht : D.Transition t u) :
    D.Chain (n + 1) s u := by
  induction h with
  | nil _ => exact .cons ht (.nil ht.2.2)
  | cons hs _ ih => exact .cons hs (ih ht)

-- Review role: SUPPORT | History.finite_predecessors
theorem finite_predecessors (m : Nat) {s : State} (hs : D.admitted s) :
    ∃ p, D.Chain m p s := by
  induction m generalizing s with
  | zero => exact ⟨s, .nil hs⟩
  | succ m ih =>
    obtain ⟨p, hp, hps⟩ := D.prior hs
    obtain ⟨q, hq⟩ := ih hp
    exact ⟨q, hq.snoc D ⟨hp, hps, hs⟩⟩

-- Review role: SUPPORT | History.finite_successors
theorem finite_successors (B : D.ReproductiveBranch) (n : Nat)
    {s : State} (hs : D.admitted s) : ∃ t, D.Chain n s t := by
  induction n generalizing s with
  | zero => exact ⟨s, .nil hs⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := B.continues hs
    obtain ⟨u, hu⟩ := ih ht.2.2
    exact ⟨u, .cons ht hu⟩

/-- DRK §3 proposition, with the central admitted state kept explicit. -/
-- Review role: SUPPORT | History.finite_prior_and_further_closure
theorem finite_prior_and_further_closure (B : D.ReproductiveBranch)
    (m n : Nat) {s : State} (hs : D.admitted s) :
    ∃ p t, D.Chain m p s ∧ D.Chain n s t := by
  obtain ⟨p, hp⟩ := D.finite_predecessors m hs
  obtain ⟨t, ht⟩ := D.finite_successors B n hs
  exact ⟨p, t, hp, ht⟩

end Drk.DRK.ClosureProposal.AdmittedDomain

/-! Actual recursion shares the same generic history for all whole-state types. -/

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

/-- Prior production and renewed output admission give equality, not just
forward invariance, of the admitted set with its produced image. -/
-- Review role: MAIN | History.admitted_image_eq
theorem admitted_image_eq (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) :
    P.successor '' {s | D.admitted s} = {s | D.admitted s} := by
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (produced_transition P D B hp).2.2
  · intro hs
    obtain ⟨p, hp, hout⟩ := D.prior hs
    exact ⟨p, hp, P.successor_of_output hout⟩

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

/-- Connect the recursive update directly to the previously proved histories. -/
-- Review role: SUPPORT | History.orbit_chain
theorem orbit_chain (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : State} (hs : D.admitted s) (n : ℕ) :
    D.Chain n s (orbit P n s) := by
  induction n with
  | zero => exact .nil hs
  | succ n ih =>
    apply ih.snoc D
    exact ⟨orbit_admitted P D B hs n, orbit_output P D B hs n,
      orbit_admitted P D B hs (n + 1)⟩

end Drk.DRK.RecursiveResponse
