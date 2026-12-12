import Concise.SolutionMembership
import Drk.Papers.Logicality.GodelTraceIncompleteness

/-! Exact scope of proof-carrying membership for the unchanged checker.
These are Lean proofs about the implemented construction. No assertion here
identifies semantic carriage with certification of every mathematical truth.
-/

namespace Concise.FoundationBoundary

open Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Concise.SolutionMembership

/-- A concrete infinite family of arithmetic propositions is realized for
both signs; no truth or source-admission premise is supplied by the caller. -/
theorem numeral_sum_members (compact : Bool) (ρ : ℕ → ℕ) (a b : ℕ) :
    ∃ (s : (datum compact).State) (q : ℕ),
      ProofMember s ρ q (.equal (.plus (.lit a) (.lit b)) (.lit (a + b))) := by
  apply (supported_solution_iff compact ρ _ (by rfl) (by rfl)).2
  rfl

/-- A formula carried as true in the solution need not have a certificate
in its current internal calculus. This witness is already proved closed. -/
theorem true_closed_without_member (compact : Bool) (ρ : ℕ → ℕ) :
    ∃ φ : NFormula, formulaRegisters φ = ∅ ∧ numberFormula ρ φ ∧
      ¬ ∃ (s : (datum compact).State) (q : ℕ), ProofMember s ρ q φ := by
  refine ⟨godelTraceFormula, godelTraceFormula_closed, godelTraceFormula_true ρ, ?_⟩
  rintro ⟨s, q, h⟩
  exact godelTraceFormula_unprovable ⟨q, SolutionMembership.proofMember_checked h⟩

/-- The supported-fragment boundary follows from its proved completeness
and the concrete unprovability theorem, rather than an imposed exclusion. -/
theorem diagonal_outside_supported_fragment : traceSupported godelTraceFormula ≠ true := by
  intro hf
  obtain ⟨s, q, h⟩ := (supported_solution_iff false (fun _ => 0) godelTraceFormula
    godelTraceFormula_closed hf).2 (godelTraceFormula_true (fun _ => 0))
  exact godelTraceFormula_unprovable ⟨q, SolutionMembership.proofMember_checked h⟩

/-- Universal certification of closed truth is false for this exact calculus.
This does not decide the open identification with the paper's intended theory. -/
theorem not_all_closed_truths_are_members (compact : Bool) (ρ : ℕ → ℕ) :
    ¬ (∀ φ : NFormula, formulaRegisters φ = ∅ → numberFormula ρ φ →
      ∃ (s : (datum compact).State) (q : ℕ), ProofMember s ρ q φ) := by
  intro h
  obtain ⟨φ, hc, ht, hn⟩ := true_closed_without_member compact ρ
  exact hn (h φ hc ht)

end Concise.FoundationBoundary
