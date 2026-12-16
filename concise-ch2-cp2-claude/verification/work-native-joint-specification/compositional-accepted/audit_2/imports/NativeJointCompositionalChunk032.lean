import NativeJointCompositionalChunk031

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof512 : P :=
  (.allIntro cProof511)

theorem cAccepted512 : checkTyped inferRule cData28795 cData29750 cData28874 cProof512 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28795 cData29750 .scalar cData28873 cProof511 cAccepted511)

def cProof513 : P :=
  (.allIntro cProof512)

theorem cAccepted513 : checkTyped inferRule cData28794 cData29313 cData28875 cProof513 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28794 cData29313 .scalar cData28874 cProof512 cAccepted512)

def cProof514 : P :=
  (.allIntro cProof513)

theorem cAccepted514 : checkTyped inferRule cData13748 cData28079 cData28876 cProof514 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData13748 cData28079 .boolean cData28875 cProof513 cAccepted513)

def cProof515 : P :=
  (.allElim .boolean cData10566 cData10500 cProof514)

theorem cAccepted515 : checkTyped inferRule cData13748 cData28079 cData28793 cProof515 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .boolean cData10566 cData10500 cData28793 cData28875 cData35384 cData35383 cProof514 (by rfl) (by rfl) (by rfl) cAccepted514 (by rfl))

def cProof516 : P :=
  (.allElim .scalar cData10568 cData10569 cProof515)

theorem cAccepted516 : checkTyped inferRule cData13748 cData28079 cData28715 cProof516 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10568 cData10569 cData28715 cData28792 cData35385 cData27696 cProof515 (by rfl) (by rfl) (by rfl) cAccepted515 (by rfl))

def cProof517 : P :=
  (.allElim .scalar cData10571 cData10572 cProof516)

theorem cAccepted517 : checkTyped inferRule cData13748 cData28079 cData28616 cProof517 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10571 cData10572 cData28616 cData28714 cData35386 cData27709 cProof516 (by rfl) (by rfl) (by rfl) cAccepted516 (by rfl))

def cProof518 : P :=
  (.allElim .scalar cData10574 cData10575 cProof517)

theorem cAccepted518 : checkTyped inferRule cData13748 cData28079 cData28515 cProof518 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10574 cData10575 cData28515 cData28615 cData35387 cData27702 cProof517 (by rfl) (by rfl) (by rfl) cAccepted517 (by rfl))

def cProof519 : P :=
  (.allElim .scalar cData10577 cData10578 cProof518)

theorem cAccepted519 : checkTyped inferRule cData13748 cData28079 cData28412 cProof519 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 .scalar cData10577 cData10578 cData28412 cData28514 cData35388 cData27712 cProof518 (by rfl) (by rfl) (by rfl) cAccepted518 (by rfl))

def cProof520 : P :=
  (.allElim (.prod .scalar .scalar) cData10580 cData5533 cProof519)

theorem cAccepted520 : checkTyped inferRule cData13748 cData28079 cData28312 cProof520 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 (.prod .scalar .scalar) cData10580 cData5533 cData28312 cData28411 cData35389 cData27179 cProof519 (by rfl) (by rfl) (by rfl) cAccepted519 (by rfl))

def cProof521 : P :=
  (.allElim (.list (.prod .scalar (.prod .scalar .scalar))) cData10582 cData10583 cProof520)

theorem cAccepted521 : checkTyped inferRule cData13748 cData28079 cData28213 cProof521 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13748 cData28079 (.list (.prod .scalar (.prod .scalar .scalar))) cData10582 cData10583 cData28213 cData28311 cData35390 cData13749 cProof520 (by rfl) (by rfl) (by rfl) cAccepted520 (by rfl))

def cProof522 : P :=
  (.eqSymm cProof521)

theorem cAccepted522 : checkTyped inferRule cData13748 cData28079 cData28211 cProof522 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData13748 cData28079 cData28210 cData27668 cProof521 cAccepted521)

def cData35808 : TypedFormula cData13748 :=
  (.eq cData27668 cData35805)

def cProof523 : P :=
  (.rule (.inr (.sumMap (.prod .scalar (.prod .scalar .scalar)) (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))

theorem cAccepted523 : checkTyped inferRule cData13748 cData28079 cData35808 cProof523 = true :=
  by decide +kernel

def cData35809 : Σ a, TypedTerm cData13748 a :=
  ⟨.scalar, cData27668⟩

def cProof524 : P :=
  (.eqTrans cData11022 cProof522 cProof523)

theorem cAccepted524 : checkTyped inferRule cData13748 cData28079 cData35806 cProof524 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData13748 cData28079 .scalar cData28210 cData35805 cData27668 cData11022 cData35809 cProof522 cProof523 (by rfl) (by rfl) cAccepted522 cAccepted523)

def cProof525 : P :=
  (.impElim cData11023 cProof468 cProof524)

theorem cAccepted525 : checkTyped inferRule cData13748 cData28079 cData35784 cProof525 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13748 cData28079 cData35784 cData35806 cData11023 cProof468 cProof524 (by rfl) cAccepted468 cAccepted524)

def cProof526 : P :=
  (.impElim cData11024 cProof467 cProof525)

theorem cAccepted526 : checkTyped inferRule cData13748 cData28079 cData35783 cProof526 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13748 cData28079 cData35783 cData35784 cData11024 cProof467 cProof525 (by rfl) cAccepted467 cAccepted525)

def cProof527 : P :=
  (.funExt cProof526)

theorem cAccepted527 : checkTyped inferRule cData13741 cData27436 cData35762 cProof527 = true :=
  (NativeJointStructuralComposition.funExt inferRule cData13741 cData27436 cData27753 cData35718 cProof526 cAccepted526)
end Concise.NativeJointCompositionalCertificate
