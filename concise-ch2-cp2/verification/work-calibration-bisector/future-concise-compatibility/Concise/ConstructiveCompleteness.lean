import Concise.ConstructiveScopeLegacy
import Concise.ConstructiveTraceChecker
import Concise.ConstructiveSoundness
import Drk.Papers.Logicality.TraceFormulaDerivations

/-! Direct completeness for the exact inherited recognized trace fragment.
Truth is a hypothesis of this metatheorem, not a checker branch. The bounded
negated-existential semantics retain their classical double-negation boundary;
this theorem makes no extracted proof-search or empty-axiom promise. -/
namespace Concise.ConstructiveCompleteness
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker

/-- Closed order leaves are checked by the structural implementation. -/
theorem infer_closed_of_values (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n) (hle : n ≤ m) :
    ConstructiveTraceChecker.infer (.closedNotLess k a b) = some (.neg (lessAt k a b)) := by
  change (do
    let m ← closedValue a
    let n ← closedValue b
    if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = _
  rw [ha, hb]
  exact if_pos hle

/-- Finite witnesses are assembled by induction, for arbitrary starting index.
No choice of an infinite family of proof trees is required. -/
theorem children_from_derivations (i : Nat) (row : NFormula) (start count : Nat)
    (h : ∀ j, j < count → ∃ p : TraceProof,
      ConstructiveTraceChecker.infer p = some (substituteNFormula i (start+j) row)) :
    ∃ ps : List TraceProof, ps.length = count ∧
      ConstructiveTraceChecker.checkChildren i row start ps = true := by
  induction count generalizing start with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ count ih =>
    obtain ⟨p, hp⟩ := h 0 (Nat.zero_lt_succ count)
    have tail : ∀ j, j < count → ∃ p : TraceProof,
        ConstructiveTraceChecker.infer p = some (substituteNFormula i ((start+1)+j) row) := by
      intro j hj
      obtain ⟨q, hq⟩ := h (j+1) (Nat.succ_lt_succ hj)
      have e : start+(j+1) = (start+1)+j :=
        (congrArg (fun n => start+n) (Nat.add_comm j 1)).trans (Nat.add_assoc start 1 j).symm
      exact ⟨q, e ▸ hq⟩
    obtain ⟨ps, hlen, hps⟩ := ih (start+1) tail
    refine ⟨p::ps, congrArg Nat.succ hlen, ?_⟩
    have hp' : ConstructiveTraceChecker.infer p = some (substituteNFormula i start row) := hp
    have hd : decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) = true :=
      decide_eq_true hp'
    change (decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) &&
      ConstructiveTraceChecker.checkChildren i row (start+1) ps) = true
    exact (congrArg (fun v => v && ConstructiveTraceChecker.checkChildren i row (start+1) ps) hd).trans hps

theorem traceSupported_derivation (φ : NFormula) (hs : TraceSupported φ)
    (hclosed : formulaRegisters φ = ∅) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ :=
  ScopeCompletenessLegacy.complete_with_legacy_inputs φ hclosed
    (ConstructiveScope.traceSupported_legacy φ ▸
      (ConstructiveScope.recognized_legacy φ).2 hs) ρ htrue

/-- Exact old recognized language and hypotheses, with the actual structural
inference as conclusion. No old inference or completeness comparison is used. -/
theorem traceSupported_complete (φ : NFormula) (hclosed : formulaRegisters φ = ∅)
    (hsupported : traceSupported φ = true) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ :=
  ScopeCompletenessLegacy.complete_with_legacy_inputs φ hclosed hsupported ρ htrue

end Concise.ConstructiveCompleteness
