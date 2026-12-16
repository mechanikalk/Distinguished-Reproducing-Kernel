import NativeJointElaborationCorrect
import NativeJointSentence

/-! Cached intrinsic syntax for the fixed literal sentence. The successful
elaboration theorem proves the syntactic fallback is never selected.
Neither declaration supplies a proof of the interpreted sentence. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace Concise.NativeJointSentenceStaged
open NativeJointSyntax NativeJointElaboration

def sentence : TypedFormula [] :=
  (elaborateFormula [] NativeJointSentence.sentence).getD .falsity

theorem erases : eraseFormula sentence = NativeJointSentence.sentence := by rfl

theorem elaborates : elaborateFormula [] NativeJointSentence.sentence = some sentence := by rfl

end Concise.NativeJointSentenceStaged
