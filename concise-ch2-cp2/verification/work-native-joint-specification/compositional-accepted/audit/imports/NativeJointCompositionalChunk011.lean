import NativeJointCompositionalChunk010

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof176 : P :=
  (.allElim (.prod .scalar .scalar) cData10511 cData10512 cProof175)

theorem cAccepted176 : checkTyped inferRule cData6894 cData8696 cData8746 cProof176 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData6894 cData8696 (.prod .scalar .scalar) cData10511 cData10512 cData8746 cData8806 cData10510 cData6898 cProof175 (by rfl) (by rfl) (by rfl) cAccepted175 (by rfl))

def cProof177 : P :=
  .eqRefl

theorem cAccepted177 : checkTyped inferRule cData6894 cData8696 cData10513 cProof177 = true :=
  by decide +kernel

def cProof178 : P :=
  (.eqSubst .scalar cData10514 cData10515 cData10516 cProof176 cProof177)

theorem cAccepted178 : checkTyped inferRule cData6894 cData8696 cData8744 cProof178 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData6894 cData8696 .scalar cData10514 cData10515 cData10516 cData8744 cData10556 cData10557 cData10558 cData8742 cData6958 cProof176 cProof177 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted176 cAccepted177 (by rfl))

def cProof179 : P :=
  (.impElim cData10559 cProof148 cProof178)

theorem cAccepted179 : checkTyped inferRule cData6894 cData8696 cData8725 cProof179 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData6894 cData8696 cData8725 cData8744 cData10559 cProof148 cProof178 (by rfl) cAccepted148 cAccepted178)

def cProof180 : P :=
  (.impElim cData10560 cProof147 cProof179)

theorem cAccepted180 : checkTyped inferRule cData6894 cData8696 cData8480 cProof180 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData6894 cData8696 cData8480 cData8725 cData10560 cProof147 cProof179 (by rfl) cAccepted147 cAccepted179)

def cProof181 : P :=
  (.allIntro cProof180)

theorem cAccepted181 : checkTyped inferRule cData6892 cData8457 cData8481 cProof181 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6892 cData8457 (.prod .scalar (.prod .scalar .scalar)) cData8480 cProof180 cAccepted180)

def cProof182 : P :=
  (.impElim cData10561 cProof146 cProof181)

theorem cAccepted182 : checkTyped inferRule cData6892 cData8457 cData8479 cProof182 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData6892 cData8457 cData8479 cData8481 cData10561 cProof146 cProof181 (by rfl) cAccepted146 cAccepted181)

def cProof183 : P :=
  (.eqTrans cData10563 cProof145 cProof182)

theorem cAccepted183 : checkTyped inferRule cData6892 cData8457 cData6961 cProof183 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData6892 cData8457 .scalar cData6933 cData6960 cData8477 cData10563 cData10562 cProof145 cProof182 (by rfl) (by rfl) cAccepted145 cAccepted182)

def cProof184 : P :=
  (.allIntro cProof183)

theorem cAccepted184 : checkTyped inferRule cData6891 cData8242 cData6962 cProof184 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6891 cData8242 (.list (.prod .scalar (.prod .scalar .scalar))) cData6961 cProof183 cAccepted183)

def cProof185 : P :=
  (.allIntro cProof184)

theorem cAccepted185 : checkTyped inferRule cData6890 cData8042 cData6963 cProof185 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6890 cData8042 (.prod .scalar .scalar) cData6962 cProof184 cAccepted184)

def cProof186 : P :=
  (.allIntro cProof185)

theorem cAccepted186 : checkTyped inferRule cData6889 cData7828 cData6964 cProof186 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6889 cData7828 .scalar cData6963 cProof185 cAccepted185)

def cProof187 : P :=
  (.allIntro cProof186)

theorem cAccepted187 : checkTyped inferRule cData6888 cData7613 cData6965 cProof187 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6888 cData7613 .scalar cData6964 cProof186 cAccepted186)

def cProof188 : P :=
  (.allIntro cProof187)

theorem cAccepted188 : checkTyped inferRule cData6887 cData7398 cData6966 cProof188 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6887 cData7398 .scalar cData6965 cProof187 cAccepted187)

def cProof189 : P :=
  (.allIntro cProof188)

theorem cAccepted189 : checkTyped inferRule cData6886 cData7183 cData6967 cProof189 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData6886 cData7183 .scalar cData6966 cProof188 cAccepted188)

def cProof190 : P :=
  (.allIntro cProof189)

theorem cAccepted190 : checkTyped inferRule cData4251 cData6171 cData6968 cProof190 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData4251 cData6171 .boolean cData6967 cProof189 cAccepted189)

def cProof191 : P :=
  (.allElim .boolean cData10566 cData10500 cProof190)

theorem cAccepted191 : checkTyped inferRule cData4251 cData6171 cData6885 cProof191 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData4251 cData6171 .boolean cData10566 cData10500 cData6885 cData6967 cData10565 cData10564 cProof190 (by rfl) (by rfl) (by rfl) cAccepted190 (by rfl))
end Concise.NativeJointCompositionalCertificate
