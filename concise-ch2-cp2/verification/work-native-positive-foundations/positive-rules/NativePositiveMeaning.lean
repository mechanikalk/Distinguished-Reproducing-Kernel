import NativePositiveCore
import NativeJointExtensible

/-! Generic model soundness of the two new checked rules. The law interface is
explicit; a separate concrete module proves every field for Gaussian rationals.
It is not an additional native premise or an axiom declaration. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativePositiveMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionCore NativePositiveCore
universe u
variable {Scalar Index : Type u}

def numeralValue (ops : ScalarOps Scalar) : Nat → Scalar
  | 0 => ops.zero
  | 1 => ops.one
  | n + 2 => ops.add (numeralValue ops (n + 1)) ops.one

structure Laws (ops : ScalarOps Scalar) : Prop where
  normSumZero : ∀ a b, ops.add (ops.mul (ops.star a) a) (ops.mul (ops.star b) b) = ops.zero →
    a = ops.zero ∧ b = ops.zero
  positiveNumeral : ∀ n, n ≠ 0 → numeralValue ops n ≠ ops.zero

theorem numeral_eval (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ) (n : Nat) :
    evalTerm ops (typedNumeral Γ n) ρ = numeralValue ops n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (fun a => ops.add a ops.one) ih

theorem formulaAt_sound (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (Δ : List (TypedFormula Γ)) (i : Nat) (p : TypedFormula Γ)
    (h : formulaAt Δ i = some p) (hΔ : NativeJointDerivation.ContextHolds ops ρ Δ) :
    evalFormula ops p ρ := by
  induction Δ generalizing i with
  | nil => cases h
  | cons q Δ ih =>
    cases i with
    | zero => cases Option.some.inj h; exact hΔ.1
    | succ i => exact ih i h hΔ.2

theorem inferRule_sound (ops : ScalarOps Scalar) (laws : Laws ops) :
    NativeJointExtensible.RuleSound (Index := Index) ops NativePositiveCore.inferRule := by
  intro Γ Δ code p h ρ hΔ
  cases code with
  | normZero index left right first =>
    cases ha : scalar Γ left with
    | none => simp [NativePositiveCore.inferRule, ha] at h
    | some a =>
      cases hb : scalar Γ right with
      | none => simp [NativePositiveCore.inferRule, ha, hb] at h
      | some b =>
        cases hh : formulaAt Δ index with
        | none => simp [NativePositiveCore.inferRule, ha, hb, hh] at h
        | some q =>
          simp only [NativePositiveCore.inferRule, ha, hb, hh] at h
          change (if decide (q = normEquation a b) then
            some (TypedFormula.eq (if first then a else b) .zero) else none) = some p at h
          split at h
          next he =>
            have heq : q = normEquation a b := of_decide_eq_true he
            cases Option.some.inj h
            have hq := formulaAt_sound ops ρ Δ index q hh hΔ
            rw [heq] at hq
            have hz := laws.normSumZero (evalTerm ops a ρ) (evalTerm ops b ρ) hq
            cases first with
            | false => exact hz.2
            | true => exact hz.1
          next => cases h
  | numeralNonzero n =>
    simp only [NativePositiveCore.inferRule] at h
    split at h
    next hn =>
      have hn' : n ≠ 0 := by simpa using hn
      cases Option.some.inj h
      change evalTerm ops (typedNumeral Γ n) ρ ≠ ops.zero
      rw [numeral_eval]
      exact laws.positiveNumeral n hn'
    next => cases h

/-- The original rule interpretation and the two proved laws are the complete
semantic requirements of this extended checker. -/
theorem extended_sound (ops : ScalarOps Scalar) (laws : Laws ops)
    (old : NativeJointExtensible.RuleSound (Index := Index) ops NativePositiveCore.oldInfer) :
    NativeJointExtensible.RuleSound (Index := Index) ops NativePositiveCore.extendedInfer :=
  NativeJointRuleUnion.sound ops _ _ old (inferRule_sound ops laws)

end Concise.NativePositiveMeaning
