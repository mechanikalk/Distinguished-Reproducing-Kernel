import NativeJointCompositionalChunk030

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof496 : P :=
  (.allElim .scalar cData384 cData385 cProof495)

theorem cAccepted496 : checkTyped inferRule cData1122 cData1130 cData1140 cProof496 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 .scalar cData384 cData385 cData1140 cData1225 cData1227 cData1226 cProof495 (by rfl) (by rfl) (by rfl) cAccepted495 (by rfl))

def cProof497 : P :=
  (.allElim .scalar cData389 cData390 cProof496)

theorem cAccepted497 : checkTyped inferRule cData1122 cData1130 cData1139 cProof497 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 .scalar cData389 cData390 cData1139 cData1228 cData1230 cData1229 cProof496 (by rfl) (by rfl) (by rfl) cAccepted496 (by rfl))

def cProof498 : P :=
  (.allElim .scalar cData394 cData395 cProof497)

theorem cAccepted498 : checkTyped inferRule cData1122 cData1130 cData1138 cProof498 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 .scalar cData394 cData395 cData1138 cData1231 cData1233 cData1232 cProof497 (by rfl) (by rfl) (by rfl) cAccepted497 (by rfl))

def cProof499 : P :=
  (.allElim (.prod .scalar .scalar) cData400 cData401 cProof498)

theorem cAccepted499 : checkTyped inferRule cData1122 cData1130 cData1137 cProof499 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 (.prod .scalar .scalar) cData400 cData401 cData1137 cData1235 cData1237 cData1236 cProof498 (by rfl) (by rfl) (by rfl) cAccepted498 (by rfl))

def cProof500 : P :=
  (.allElim (.prod .scalar .scalar) cData405 cData406 cProof499)

theorem cAccepted500 : checkTyped inferRule cData1122 cData1130 cData1136 cProof500 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 (.prod .scalar .scalar) cData405 cData406 cData1136 cData1238 cData1240 cData1239 cProof499 (by rfl) (by rfl) (by rfl) cAccepted499 (by rfl))

def cProof501 : P :=
  .eqRefl

theorem cAccepted501 : checkTyped inferRule cData1122 cData1130 cData1241 cProof501 = true :=
  by decide +kernel

def cProof502 : P :=
  (.eqSubst .scalar cData408 cData409 cData410 cProof500 cProof501)

theorem cAccepted502 : checkTyped inferRule cData1122 cData1130 cData1135 cProof502 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData1122 cData1130 .scalar cData408 cData409 cData410 cData1135 cData1242 cData1244 cData1246 cData1243 cData1245 cProof500 cProof501 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted500 cAccepted501 (by rfl))

def cProof503 : P :=
  (.impElim cData416 cProof472 cProof502)

theorem cAccepted503 : checkTyped inferRule cData1122 cData1130 cData1133 cProof503 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1122 cData1130 cData1133 cData1135 cData416 cProof472 cProof502 (by rfl) cAccepted472 cAccepted502)

def cProof504 : P :=
  (.impElim cData417 cProof471 cProof503)

theorem cAccepted504 : checkTyped inferRule cData1122 cData1130 cData1131 cProof504 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1122 cData1130 cData1131 cData1133 cData417 cProof471 cProof503 (by rfl) cAccepted471 cAccepted503)

def cProof505 : P :=
  (.allIntro cProof504)

theorem cAccepted505 : checkTyped inferRule cData1108 cData1116 cData1121 cProof505 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1108 cData1116 (.prod .scalar (.prod .scalar .scalar)) cData1131 cProof504 cAccepted504)

def cProof506 : P :=
  (.impElim cData418 cProof470 cProof505)

theorem cAccepted506 : checkTyped inferRule cData1108 cData1116 cData1119 cProof506 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1108 cData1116 cData1119 cData1121 cData418 cProof470 cProof505 (by rfl) cAccepted470 cAccepted505)

def cProof507 : P :=
  (.eqTrans cData423 cProof469 cProof506)

theorem cAccepted507 : checkTyped inferRule cData1108 cData1116 cData1117 cProof507 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData1108 cData1116 .scalar cData1247 cData1248 cData1249 cData423 cData1250 cProof469 cProof506 (by rfl) (by rfl) cAccepted469 cAccepted506)

def cProof508 : P :=
  (.allIntro cProof507)

theorem cAccepted508 : checkTyped inferRule cData1098 cData1106 cData1107 cProof508 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1098 cData1106 (.list (.prod .scalar (.prod .scalar .scalar))) cData1117 cProof507 cAccepted507)

def cProof509 : P :=
  (.allIntro cProof508)

theorem cAccepted509 : checkTyped inferRule cData1088 cData1096 cData1097 cProof509 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1088 cData1096 (.prod .scalar .scalar) cData1107 cProof508 cAccepted508)

def cProof510 : P :=
  (.allIntro cProof509)

theorem cAccepted510 : checkTyped inferRule cData1078 cData1086 cData1087 cProof510 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1078 cData1086 .scalar cData1097 cProof509 cAccepted509)

def cProof511 : P :=
  (.allIntro cProof510)

theorem cAccepted511 : checkTyped inferRule cData1068 cData1076 cData1077 cProof511 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1068 cData1076 .scalar cData1087 cProof510 cAccepted510)
end Concise.NativeJointCompositionalCertificate
