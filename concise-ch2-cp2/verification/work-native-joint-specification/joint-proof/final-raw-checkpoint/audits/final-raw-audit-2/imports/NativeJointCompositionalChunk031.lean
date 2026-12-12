import NativeJointCompositionalChunk030

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof496 : P :=
  (.allElim .scalar cData10499 cData10500 cProof495)

theorem cAccepted496 : checkTyped inferRule cData28802 cData32326 cData32630 cProof496 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10499 cData10500 cData32630 cData32700 cData35334 cData28809 cProof495 (by rfl) (by rfl) (by rfl) cAccepted495 (by rfl))

def cProof497 : P :=
  (.allElim .scalar cData10502 cData10503 cProof496)

theorem cAccepted497 : checkTyped inferRule cData28802 cData32326 cData32560 cProof497 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10502 cData10503 cData32560 cData32629 cData35335 cData28813 cProof496 (by rfl) (by rfl) (by rfl) cAccepted496 (by rfl))

def cProof498 : P :=
  (.allElim .scalar cData10505 cData10506 cProof497)

theorem cAccepted498 : checkTyped inferRule cData28802 cData32326 cData32491 cProof498 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10505 cData10506 cData32491 cData32559 cData35336 cData28815 cProof497 (by rfl) (by rfl) (by rfl) cAccepted497 (by rfl))

def cProof499 : P :=
  (.allElim (.prod .scalar .scalar) cData10508 cData10509 cProof498)

theorem cAccepted499 : checkTyped inferRule cData28802 cData32326 cData32435 cProof499 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 (.prod .scalar .scalar) cData10508 cData10509 cData32435 cData32490 cData35337 cData28823 cProof498 (by rfl) (by rfl) (by rfl) cAccepted498 (by rfl))

def cProof500 : P :=
  (.allElim (.prod .scalar .scalar) cData10511 cData10512 cProof499)

theorem cAccepted500 : checkTyped inferRule cData28802 cData32326 cData32376 cProof500 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 (.prod .scalar .scalar) cData10511 cData10512 cData32376 cData32434 cData35338 cData28806 cProof499 (by rfl) (by rfl) (by rfl) cAccepted499 (by rfl))

def cProof501 : P :=
  .eqRefl

theorem cAccepted501 : checkTyped inferRule cData28802 cData32326 cData35339 cProof501 = true :=
  by decide +kernel

def cProof502 : P :=
  (.eqSubst .scalar cData10514 cData10515 cData10516 cProof500 cProof501)

theorem cAccepted502 : checkTyped inferRule cData28802 cData32326 cData32374 cProof502 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData28802 cData32326 .scalar cData10514 cData10515 cData10516 cData32374 cData35379 cData35380 cData35381 cData32372 cData28866 cProof500 cProof501 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted500 cAccepted501 (by rfl))

def cProof503 : P :=
  (.impElim cData10559 cProof472 cProof502)

theorem cAccepted503 : checkTyped inferRule cData28802 cData32326 cData32355 cProof503 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData32355 cData32374 cData10559 cProof472 cProof502 (by rfl) cAccepted472 cAccepted502)

def cProof504 : P :=
  (.impElim cData10560 cProof471 cProof503)

theorem cAccepted504 : checkTyped inferRule cData28802 cData32326 cData31888 cProof504 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData31888 cData32355 cData10560 cProof471 cProof503 (by rfl) cAccepted471 cAccepted503)

def cProof505 : P :=
  (.allIntro cProof504)

theorem cAccepted505 : checkTyped inferRule cData28800 cData31865 cData31889 cProof505 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28800 cData31865 (.prod .scalar (.prod .scalar .scalar)) cData31888 cProof504 cAccepted504)

def cProof506 : P :=
  (.impElim cData10561 cProof470 cProof505)

theorem cAccepted506 : checkTyped inferRule cData28800 cData31865 cData31887 cProof506 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28800 cData31865 cData31887 cData31889 cData10561 cProof470 cProof505 (by rfl) cAccepted470 cAccepted505)

def cProof507 : P :=
  (.eqTrans cData10563 cProof469 cProof506)

theorem cAccepted507 : checkTyped inferRule cData28800 cData31865 cData28869 cProof507 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData28800 cData31865 .scalar cData28841 cData28868 cData31885 cData10563 cData35382 cProof469 cProof506 (by rfl) (by rfl) cAccepted469 cAccepted506)

def cProof508 : P :=
  (.allIntro cProof507)

theorem cAccepted508 : checkTyped inferRule cData28799 cData31428 cData28870 cProof508 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28799 cData31428 (.list (.prod .scalar (.prod .scalar .scalar))) cData28869 cProof507 cAccepted507)

def cProof509 : P :=
  (.allIntro cProof508)

theorem cAccepted509 : checkTyped inferRule cData28798 cData31060 cData28871 cProof509 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28798 cData31060 (.prod .scalar .scalar) cData28870 cProof508 cAccepted508)

def cProof510 : P :=
  (.allIntro cProof509)

theorem cAccepted510 : checkTyped inferRule cData28797 cData30624 cData28872 cProof510 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28797 cData30624 .scalar cData28871 cProof509 cAccepted509)

def cProof511 : P :=
  (.allIntro cProof510)

theorem cAccepted511 : checkTyped inferRule cData28796 cData30187 cData28873 cProof511 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28796 cData30187 .scalar cData28872 cProof510 cAccepted510)
end Concise.NativeJointCompositionalCertificate
