import NativeJointGenericSentence
namespace Concise.NativeJointCompactProbe
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def sentence : TypedFormula [] :=
  (elaborateFormula [] NativeJointSentence.sentence).getD .falsity

theorem elaborates : elaborateFormula [] NativeJointSentence.sentence = some sentence := by rfl

theorem erases : eraseFormula sentence = NativeJointSentence.sentence :=
  elaborateFormula_erases elaborates

theorem full_semantics (ops : ScalarOps Scalar) (Index : Type u) :
    evalFormula (Index := Index) ops sentence .nil ↔ NativeJointGenericSentence.Sentence ops Index := by rfl
end Concise.NativeJointCompactProbe
