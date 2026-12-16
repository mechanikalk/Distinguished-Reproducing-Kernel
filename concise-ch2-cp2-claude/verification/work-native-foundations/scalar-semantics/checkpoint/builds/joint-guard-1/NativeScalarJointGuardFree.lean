import NativeScalarProofRestriction
import NativeJointSpecificationLiteral
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeScalarJointGuardFree
open NativeJointSpecificationLiteral NativeScalarProofRestriction

def codeGuardFree : RuleCode → Bool
  | .inl (.inl scalar) => decide (scalar.guardIndices = [])
  | _ => true

/-- Kernel-checked syntactic fact about the unchanged complete joint proof.
This does not re-encode the proof or recheck its mathematical conclusion. -/
theorem certificate_guard_free : allRules codeGuardFree certificate = true := by decide

end Concise.NativeScalarJointGuardFree
