import Drk.Papers.DistinguishedReproducingKernel.Closure

/-! DRK §3: finite prior and further closure, conditional on a branch. -/

namespace Drk.DRK.ClosureProposal.AdmittedDomain

universe u v
variable {Kernel : Type u} {State : Type v} [Zero Kernel]
variable {P : ClosureProposal Kernel State} (D : P.AdmittedDomain)

/-- Every vertex is admitted; every edge is exact return of the same kernel. -/
inductive Chain : Nat → State → State → Prop where
  | nil {s} : D.admitted s → Chain 0 s s
  | cons {n s t u} : D.Transition s t → Chain n t u → Chain (n + 1) s u

theorem Chain.start_admitted {n s t} (h : D.Chain n s t) : D.admitted s := by
  cases h with
  | nil hs => exact hs
  | cons hs _ => exact hs.1

theorem Chain.end_admitted {n s t} (h : D.Chain n s t) : D.admitted t := by
  induction h with
  | nil hs => exact hs
  | cons _ _ ih => exact ih

theorem Chain.snoc {n s t u} (h : D.Chain n s t) (ht : D.Transition t u) :
    D.Chain (n + 1) s u := by
  induction h with
  | nil _ => exact .cons ht (.nil ht.2.2)
  | cons hs _ ih => exact .cons hs (ih ht)

theorem finite_predecessors (m : Nat) {s : State} (hs : D.admitted s) :
    ∃ p, D.Chain m p s := by
  induction m generalizing s with
  | zero => exact ⟨s, .nil hs⟩
  | succ m ih =>
    obtain ⟨p, hp, hps⟩ := D.prior hs
    obtain ⟨q, hq⟩ := ih hp
    exact ⟨q, hq.snoc D ⟨hp, hps, hs⟩⟩

theorem finite_successors (B : D.ReproductiveBranch) (n : Nat)
    {s : State} (hs : D.admitted s) : ∃ t, D.Chain n s t := by
  induction n generalizing s with
  | zero => exact ⟨s, .nil hs⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := B.continues hs
    obtain ⟨u, hu⟩ := ih ht.2.2
    exact ⟨u, .cons ht hu⟩

/-- DRK §3 proposition, with the central admitted state kept explicit. -/
theorem finite_prior_and_further_closure (B : D.ReproductiveBranch)
    (m n : Nat) {s : State} (hs : D.admitted s) :
    ∃ p t, D.Chain m p s ∧ D.Chain n s t := by
  obtain ⟨p, hp⟩ := D.finite_predecessors m hs
  obtain ⟨t, ht⟩ := D.finite_successors B n hs
  exact ⟨p, t, hp, ht⟩

end Drk.DRK.ClosureProposal.AdmittedDomain
