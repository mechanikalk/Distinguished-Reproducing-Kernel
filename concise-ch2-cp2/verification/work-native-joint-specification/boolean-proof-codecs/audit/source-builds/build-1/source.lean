import NativeJointExtendedCodecs
import NativeJointBooleanCheckerSoundness

/-! The exact existing extended proof/formula numeral codecs paired with the
sound Boolean evaluator. Serialization and rule payloads are unchanged. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointBooleanProofCodecs
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs

variable {RuleCode : Type}

def rawCheck (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proofCode formulaCode : Nat) : Bool :=
  match decodeProof codec proofCode, decodeFormula formulaCode with
  | some p, some f => NativeJointBooleanChecker.check inferRule p f
  | _, _ => false

theorem rawCheck_encode (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proof : Proof RuleCode) (formula : Formula) :
    rawCheck codec inferRule (encodeProof codec proof) (encodeFormula formula) =
      NativeJointBooleanChecker.check inferRule proof formula := by
  unfold rawCheck
  rw [decodeProof_encode, decodeFormula_encode]

theorem rawCheck_decoded (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proofCode formulaCode : Nat) (h : rawCheck codec inferRule proofCode formulaCode = true) :
    ∃ proof formula, decodeProof codec proofCode = some proof ∧
      decodeFormula formulaCode = some formula ∧
      NativeJointBooleanChecker.check inferRule proof formula = true := by
  unfold rawCheck at h
  cases hp : decodeProof codec proofCode with
  | none => simp only [hp, Bool.false_eq_true] at h
  | some proof =>
    cases hf : decodeFormula formulaCode with
    | none => simp only [hp, hf, Bool.false_eq_true] at h
    | some formula =>
      simp only [hp, hf] at h
      exact ⟨proof, formula, rfl, rfl, h⟩

theorem rawCheck_sound (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (ops : NativeJointTypedMeaning.ScalarOps Scalar)
    (hr : RuleSound (Index := Index) ops inferRule)
    (proofCode formulaCode : Nat) (h : rawCheck codec inferRule proofCode formulaCode = true) :
    ∃ formula, decodeFormula formulaCode = some formula ∧
      NativeJointTypedMeaning.RawHolds (Index := Index) ops .nil formula := by
  obtain ⟨proof, formula, _, hf, hc⟩ := rawCheck_decoded codec inferRule proofCode formulaCode h
  exact ⟨formula, hf, NativeJointBooleanChecker.check_sound ops hr proof formula hc⟩

end Concise.NativeJointBooleanProofCodecs
