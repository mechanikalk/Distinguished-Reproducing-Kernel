import NativeJointCombinedCore
import NativeJointFiniteInference
import NativeJointCertificateBuilders
import NativeJointBooleanChecker

/-! General syntactic positive-foundation rules. This is a new checker extension,
not acceptance by the old rule language. Every old proof embeds unchanged except
for rule tags; no rule identifies a whole target theorem. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativePositiveCore
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
open NativeJointScalarReflectionCore

inductive RuleCode where
  | normZero (index : Nat) (left right : Term) (first : Bool)
  | numeralNonzero (n : Nat)

def numeral : Nat → Term
  | 0 => .zero
  | 1 => .one
  | n + 2 => .add (numeral (n + 1)) .one

def typedNumeral (Γ : List Ty) : Nat → TypedTerm Γ .scalar
  | 0 => .zero
  | 1 => .one
  | n + 2 => .add (typedNumeral Γ (n + 1)) .one

def normEquation (a b : ScalarTerm Γ) : TypedFormula Γ :=
  .eq (.add (.mul (.star a) a) (.mul (.star b) b)) .zero

def inferRule (Γ : List Ty) (Δ : List (TypedFormula Γ)) : RuleCode → Option (TypedFormula Γ)
  | .normZero index left right first => do
      let a ← scalar Γ left
      let b ← scalar Γ right
      let h ← formulaAt Δ index
      if decide (h = normEquation a b) then
        return .eq (if first then a else b) .zero
      else none
  | .numeralNonzero n =>
      if n != 0 then some (.imp (.eq (typedNumeral Γ n) .zero) .falsity) else none

abbrev OldRuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
abbrev ExtendedRuleCode := Sum OldRuleCode RuleCode

def oldInfer : RuleInference OldRuleCode := NativeJointRuleUnion.infer
  NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

def extendedInfer : RuleInference ExtendedRuleCode := NativeJointRuleUnion.infer oldInfer inferRule

def embedOld : Proof OldRuleCode → Proof ExtendedRuleCode :=
  NativeJointCertificateBuilders.mapRule Sum.inl

def embedCombined : Proof NativeJointCombinedCore.RuleCode → Proof ExtendedRuleCode :=
  NativeJointCertificateBuilders.mapRule (fun c => Sum.inl (Sum.inl c))

/-- Universal preservation of checking through an exact inference embedding. -/
theorem checkTyped_mapRule (f : A → B) (left : RuleInference A) (right : RuleInference B)
    (h : ∀ Γ Δ code, right Γ Δ (f code) = left Γ Δ code) (proof : Proof A) :
    ∀ Γ Δ p, NativeJointBooleanChecker.checkTyped right Γ Δ p
      (NativeJointCertificateBuilders.mapRule f proof) =
      NativeJointBooleanChecker.checkTyped left Γ Δ p proof := by
  induction proof <;> intros <;>
    simp_all only [NativeJointCertificateBuilders.mapRule, NativeJointBooleanChecker.checkTyped]

theorem check_mapRule (f : A → B) (left : RuleInference A) (right : RuleInference B)
    (h : ∀ Γ Δ code, right Γ Δ (f code) = left Γ Δ code)
    (proof : Proof A) (formula : Formula) :
    NativeJointBooleanChecker.check right (NativeJointCertificateBuilders.mapRule f proof) formula =
      NativeJointBooleanChecker.check left proof formula := by
  unfold NativeJointBooleanChecker.check NativeJointBooleanChecker.provided
  split
  · rfl
  · exact checkTyped_mapRule f left right h proof _ _ _

theorem old_check_preserved (proof : Proof OldRuleCode) (formula : Formula) :
    NativeJointBooleanChecker.check extendedInfer (embedOld proof) formula =
      NativeJointBooleanChecker.check oldInfer proof formula :=
  check_mapRule Sum.inl oldInfer extendedInfer (fun _ _ _ => rfl) proof formula

theorem combined_check_preserved (proof : Proof NativeJointCombinedCore.RuleCode) (formula : Formula) :
    NativeJointBooleanChecker.check extendedInfer (embedCombined proof) formula =
      NativeJointBooleanChecker.check NativeJointCombinedCore.inferRule proof formula :=
  check_mapRule (fun c => Sum.inl (Sum.inl c)) NativeJointCombinedCore.inferRule extendedInfer
    (fun _ _ _ => rfl) proof formula

theorem zero_numeral_rejected (Γ : List Ty) (Δ : List (TypedFormula Γ)) :
    inferRule Γ Δ (.numeralNonzero 0) = none := rfl

end Concise.NativePositiveCore
