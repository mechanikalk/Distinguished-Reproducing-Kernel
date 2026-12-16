import NativeJointCompositionalChunk025

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData35382 : Σ a, TypedTerm cData28800 a :=
  ⟨.scalar, cData31885⟩

def cProof416 : P :=
  (.eqTrans cData10563 cProof378 cProof415)

theorem cAccepted416 : checkTyped inferRule cData28800 cData31865 cData28869 cProof416 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData28800 cData31865 .scalar cData28841 cData28868 cData31885 cData10563 cData35382 cProof378 cProof415 (by rfl) (by rfl) cAccepted378 cAccepted415)

def cProof417 : P :=
  (.allIntro cProof416)

theorem cAccepted417 : checkTyped inferRule cData28799 cData31428 cData28870 cProof417 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28799 cData31428 (.list (.prod .scalar (.prod .scalar .scalar))) cData28869 cProof416 cAccepted416)

def cProof418 : P :=
  (.allIntro cProof417)

theorem cAccepted418 : checkTyped inferRule cData28798 cData31060 cData28871 cProof418 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28798 cData31060 (.prod .scalar .scalar) cData28870 cProof417 cAccepted417)

def cProof419 : P :=
  (.allIntro cProof418)

theorem cAccepted419 : checkTyped inferRule cData28797 cData30624 cData28872 cProof419 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28797 cData30624 .scalar cData28871 cProof418 cAccepted418)

def cProof420 : P :=
  (.allIntro cProof419)

theorem cAccepted420 : checkTyped inferRule cData28796 cData30187 cData28873 cProof420 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28796 cData30187 .scalar cData28872 cProof419 cAccepted419)

def cProof421 : P :=
  (.allIntro cProof420)

theorem cAccepted421 : checkTyped inferRule cData28795 cData29750 cData28874 cProof421 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28795 cData29750 .scalar cData28873 cProof420 cAccepted420)

def cProof422 : P :=
  (.allIntro cProof421)

theorem cAccepted422 : checkTyped inferRule cData28794 cData29313 cData28875 cProof422 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28794 cData29313 .scalar cData28874 cProof421 cAccepted421)

def cProof423 : P :=
  (.allIntro cProof422)

theorem cAccepted423 : checkTyped inferRule cData13748 cData28079 cData28876 cProof423 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData13748 cData28079 .boolean cData28875 cProof422 cAccepted422)

def cData35383 : TypedTerm cData13748 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData35384 : Σ a, TypedTerm cData13748 a :=
  ⟨.boolean, cData35383⟩

def cProof424 : P :=
  (.allElim .boolean cData10566 cData10500 cProof423)

theorem cAccepted424 : checkTyped inferRule cData13748 cData28079 cData28793 cProof424 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .boolean cData10566 cData10500 cData28793 cData28875 cData35384 cData35383 cProof423 (by rfl) (by rfl) (by rfl) cAccepted423 (by rfl))

def cData35385 : Σ a, TypedTerm cData13748 a :=
  ⟨.scalar, cData27696⟩

def cProof425 : P :=
  (.allElim .scalar cData10568 cData10569 cProof424)

theorem cAccepted425 : checkTyped inferRule cData13748 cData28079 cData28715 cProof425 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10568 cData10569 cData28715 cData28792 cData35385 cData27696 cProof424 (by rfl) (by rfl) (by rfl) cAccepted424 (by rfl))

def cData35386 : Σ a, TypedTerm cData13748 a :=
  ⟨.scalar, cData27709⟩

def cProof426 : P :=
  (.allElim .scalar cData10571 cData10572 cProof425)

theorem cAccepted426 : checkTyped inferRule cData13748 cData28079 cData28616 cProof426 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10571 cData10572 cData28616 cData28714 cData35386 cData27709 cProof425 (by rfl) (by rfl) (by rfl) cAccepted425 (by rfl))

def cData35387 : Σ a, TypedTerm cData13748 a :=
  ⟨.scalar, cData27702⟩

def cProof427 : P :=
  (.allElim .scalar cData10574 cData10575 cProof426)

theorem cAccepted427 : checkTyped inferRule cData13748 cData28079 cData28515 cProof427 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10574 cData10575 cData28515 cData28615 cData35387 cData27702 cProof426 (by rfl) (by rfl) (by rfl) cAccepted426 (by rfl))

def cData35388 : Σ a, TypedTerm cData13748 a :=
  ⟨.scalar, cData27712⟩

def cProof428 : P :=
  (.allElim .scalar cData10577 cData10578 cProof427)

theorem cAccepted428 : checkTyped inferRule cData13748 cData28079 cData28412 cProof428 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10577 cData10578 cData28412 cData28514 cData35388 cData27712 cProof427 (by rfl) (by rfl) (by rfl) cAccepted427 (by rfl))

def cData35389 : Σ a, TypedTerm cData13748 a :=
  ⟨(.prod .scalar .scalar), cData27179⟩

def cProof429 : P :=
  (.allElim (.prod .scalar .scalar) cData10580 cData5533 cProof428)

theorem cAccepted429 : checkTyped inferRule cData13748 cData28079 cData28312 cProof429 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 (.prod .scalar .scalar) cData10580 cData5533 cData28312 cData28411 cData35389 cData27179 cProof428 (by rfl) (by rfl) (by rfl) cAccepted428 (by rfl))

def cData35390 : Σ a, TypedTerm cData13748 a :=
  ⟨(.list (.prod .scalar (.prod .scalar .scalar))), cData13749⟩

def cProof430 : P :=
  (.allElim (.list (.prod .scalar (.prod .scalar .scalar))) cData10582 cData10583 cProof429)

theorem cAccepted430 : checkTyped inferRule cData13748 cData28079 cData28213 cProof430 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 (.list (.prod .scalar (.prod .scalar .scalar))) cData10582 cData10583 cData28213 cData28311 cData35390 cData13749 cProof429 (by rfl) (by rfl) (by rfl) cAccepted429 (by rfl))

def cProof431 : P :=
  (.eqSymm cProof430)

theorem cAccepted431 : checkTyped inferRule cData13748 cData28079 cData28211 cProof431 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData13748 cData28079 cData28210 cData27668 cProof430 cAccepted430)
end Concise.NativeJointCompositionalCertificate
