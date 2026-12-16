import NativeJointNormalization
import NativeJointExtensibleChecker

/-! Checked computational normalization rules. Every raw payload is elaborated
in the actual binder context. Fuel controls work, not the soundness guarantee. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointNormalizationInference
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointExtensible

inductive RuleCode where
  | termEq : Nat → Nat → Term → RuleCode
  | restoreFormula : Nat → Nat → Formula → RuleCode
  | normalizeFormula : Nat → Nat → Formula → RuleCode

inductive CheckedRule (Γ : List Ty) where
  | termEq (passes depth : Nat) (t : TypedTerm Γ a) : CheckedRule Γ
  | restoreFormula (passes depth : Nat) (p : TypedFormula Γ) : CheckedRule Γ
  | normalizeFormula (passes depth : Nat) (p : TypedFormula Γ) : CheckedRule Γ

def conclusion : CheckedRule Γ → TypedFormula Γ
  | .termEq passes depth t => .eq t (NativeJointNormalization.normalizeIter passes depth t)
  | .restoreFormula passes depth p => .imp (NativeJointNormalization.normalizeFormula passes depth p) p
  | .normalizeFormula passes depth p => .imp p (NativeJointNormalization.normalizeFormula passes depth p)

def elaborateRule (Γ : List Ty) : RuleCode → Option (CheckedRule Γ)
  | .termEq passes depth t => do
      let ⟨_, t⟩ ← elaborate Γ t
      return .termEq passes depth t
  | .restoreFormula passes depth p => do
      return .restoreFormula passes depth (← elaborateFormula Γ p)
  | .normalizeFormula passes depth p => do
      return .normalizeFormula passes depth (← elaborateFormula Γ p)

def inferRule : RuleInference RuleCode := fun Γ _ code =>
  (elaborateRule Γ code).map conclusion

/-- Builders may compute exact raw normalized syntax; the eventual proof is
still independently checked against the requested conclusion. -/
def normalizedFormula (Γ : List Ty) (passes depth : Nat) (p : Formula) : Option Formula := do
  let p ← elaborateFormula Γ p
  return eraseFormula (NativeJointNormalization.normalizeFormula passes depth p)

def normalizedTerm (Γ : List Ty) (passes depth : Nat) (t : Term) : Option Term := do
  let ⟨_, t⟩ ← elaborate Γ t
  return eraseTerm (NativeJointNormalization.normalizeIter passes depth t)

theorem conclusion_sound (ops : ScalarOps Scalar) (r : CheckedRule Γ)
    (ρ : Env Scalar Index Γ) : evalFormula ops (conclusion r) ρ := by
  cases r with
  | termEq passes depth t => exact (NativeJointNormalization.normalizeIter_sound ops passes depth t ρ).symm
  | restoreFormula passes depth p => exact (NativeJointNormalization.normalizeFormula_sound ops passes depth p ρ).mp
  | normalizeFormula passes depth p => exact (NativeJointNormalization.normalizeFormula_sound ops passes depth p ρ).mpr

theorem inferRule_sound (ops : ScalarOps Scalar) : RuleSound (Index := Index) ops inferRule := by
  intro Γ Δ code p hi ρ _
  unfold inferRule at hi
  cases he : elaborateRule Γ code with
  | none => rw [he] at hi; cases hi
  | some r =>
    rw [he] at hi
    have hp : conclusion r = p := Option.some.inj hi
    subst p
    exact conclusion_sound ops r ρ

theorem checked_sound (ops : ScalarOps Scalar) (proof : Proof RuleCode) (formula : Formula)
    (h : check inferRule proof formula = true) : RawHolds (Index := Index) ops .nil formula :=
  check_sound ops (inferRule_sound ops) proof formula h

end Concise.NativeJointNormalizationInference
