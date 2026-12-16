import Concise.ConstructiveScopeCompleteness
import Concise.ConstructiveScopeBridge

/-! Compatibility endpoints only. These old Finset statements retain their
original type-level implementation dependencies. Direct completeness does not
import or call this module. -/
namespace Concise.ScopeCompletenessLegacy
open Drk.Logicality.NativeArithmetic

theorem supported_iff (φ : NFormula) :
    Concise.ConstructiveScope.Supported φ ↔ TraceSupported φ :=
  ⟨fun h => (Concise.ConstructiveScope.recognized_legacy φ).1
      (Concise.ConstructiveScope.check_of_supported h),
   fun h => Concise.ConstructiveScope.supported_of_check φ
      ((Concise.ConstructiveScope.recognized_legacy φ).2 h)⟩

/-- The complete hypothesis conjunction is equivalent for every formula and
valuation, including unsupported, open and false formulas. -/
theorem input_iff (φ : NFormula) (ρ : Nat → Nat) :
    (Concise.ConstructiveScope.formulaClosed φ = true ∧
      Concise.ConstructiveScope.traceSupported φ = true ∧ numberFormula ρ φ) ↔
    (formulaRegisters φ = ∅ ∧ traceSupported φ = true ∧ numberFormula ρ φ) := by
  constructor
  · intro h
    exact ⟨(Concise.ConstructiveScope.formulaClosed_legacy φ).1 h.1,
      Concise.ConstructiveScope.traceSupported_legacy φ ▸ h.2.1, h.2.2⟩
  · intro h
    exact ⟨(Concise.ConstructiveScope.formulaClosed_legacy φ).2 h.1,
      (Concise.ConstructiveScope.traceSupported_legacy φ).symm ▸ h.2.1, h.2.2⟩

/-- Exact old public completeness statement, routed through the new direct
proof. This compatibility theorem is not claimed to have empty axioms. -/
theorem complete_with_legacy_inputs (φ : NFormula) (hclosed : formulaRegisters φ = ∅)
    (hsupported : traceSupported φ = true) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, Concise.ConstructiveTraceChecker.infer p = some φ :=
  Concise.ConstructiveScope.complete φ
    ((Concise.ConstructiveScope.formulaClosed_legacy φ).2 hclosed)
    ((Concise.ConstructiveScope.traceSupported_legacy φ).symm ▸ hsupported) ρ htrue

end Concise.ScopeCompletenessLegacy
