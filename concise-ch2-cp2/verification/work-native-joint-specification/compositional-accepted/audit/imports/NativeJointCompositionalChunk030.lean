import NativeJointCompositionalChunk029

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof480 : P :=
  (.allIntro cProof479)

theorem cAccepted480 : checkTyped inferRule cData32561 cData33724 cData32869 cProof480 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32561 cData33724 .scalar cData32868 cProof479 cAccepted479)

def cProof481 : P :=
  (.allIntro cProof480)

theorem cAccepted481 : checkTyped inferRule cData32492 cData33298 cData32870 cProof481 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32492 cData33298 .scalar cData32869 cProof480 cAccepted480)

def cProof482 : P :=
  (.allIntro cProof481)

theorem cAccepted482 : checkTyped inferRule cData28802 cData32326 cData32871 cProof482 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28802 cData32326 .scalar cData32870 cProof481 cAccepted481)

def cProof483 : P :=
  (.impElim cData10477 cProof473 cProof482)

theorem cAccepted483 : checkTyped inferRule cData28802 cData32326 cData32861 cProof483 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData32861 cData32871 cData10477 cProof473 cProof482 (by rfl) cAccepted473 cAccepted482)

def cProof484 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.ite (.boolean false) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.boolean false) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))

theorem cAccepted484 : checkTyped inferRule cData32704 cData35303 cData35331 cProof484 = true :=
  by decide +kernel

def cProof485 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.bound 5), (.bound 4), (.bound 3), (.bound 2), (.fst (.bound 1)), (.snd (.bound 1)), (.fst (.bound 0)), (.snd (.bound 0))] [] [] (.inv (.mul (.mul (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) [])))) (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))))))))

theorem cAccepted485 : checkTyped inferRule cData32704 cData35303 cData35330 cProof485 = true :=
  by decide +kernel

def cProof486 : P :=
  (.impElim cData10490 cProof484 cProof485)

theorem cAccepted486 : checkTyped inferRule cData32704 cData35303 cData32854 cProof486 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData32704 cData35303 cData32854 cData35330 cData10490 cProof484 cProof485 (by rfl) cAccepted484 cAccepted485)

def cProof487 : P :=
  (.allIntro cProof486)

theorem cAccepted487 : checkTyped inferRule cData32703 cData34944 cData32855 cProof487 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32703 cData34944 (.prod .scalar .scalar) cData32854 cProof486 cAccepted486)

def cProof488 : P :=
  (.allIntro cProof487)

theorem cAccepted488 : checkTyped inferRule cData32702 cData34576 cData32856 cProof488 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32702 cData34576 (.prod .scalar .scalar) cData32855 cProof487 cAccepted487)

def cProof489 : P :=
  (.allIntro cProof488)

theorem cAccepted489 : checkTyped inferRule cData32631 cData34150 cData32857 cProof489 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32631 cData34150 .scalar cData32856 cProof488 cAccepted488)

def cProof490 : P :=
  (.allIntro cProof489)

theorem cAccepted490 : checkTyped inferRule cData32561 cData33724 cData32858 cProof490 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32561 cData33724 .scalar cData32857 cProof489 cAccepted489)

def cProof491 : P :=
  (.allIntro cProof490)

theorem cAccepted491 : checkTyped inferRule cData32492 cData33298 cData32859 cProof491 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32492 cData33298 .scalar cData32858 cProof490 cAccepted490)

def cProof492 : P :=
  (.allIntro cProof491)

theorem cAccepted492 : checkTyped inferRule cData28802 cData32326 cData32860 cProof492 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28802 cData32326 .scalar cData32859 cProof491 cAccepted491)

def cProof493 : P :=
  (.impElim cData10491 cProof483 cProof492)

theorem cAccepted493 : checkTyped inferRule cData28802 cData32326 cData32850 cProof493 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData32850 cData32860 cData10491 cProof483 cProof492 (by rfl) cAccepted483 cAccepted492)

def cProof494 : P :=
  (.allElim .boolean cData10493 cData10494 cProof493)

theorem cAccepted494 : checkTyped inferRule cData28802 cData32326 cData32773 cProof494 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .boolean cData10493 cData10494 cData32773 cData32849 cData35332 cData28821 cProof493 (by rfl) (by rfl) (by rfl) cAccepted493 (by rfl))

def cProof495 : P :=
  (.allElim .scalar cData10496 cData10497 cProof494)

theorem cAccepted495 : checkTyped inferRule cData28802 cData32326 cData32701 cProof495 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10496 cData10497 cData32701 cData32772 cData35333 cData28805 cProof494 (by rfl) (by rfl) (by rfl) cAccepted494 (by rfl))
end Concise.NativeJointCompositionalCertificate
