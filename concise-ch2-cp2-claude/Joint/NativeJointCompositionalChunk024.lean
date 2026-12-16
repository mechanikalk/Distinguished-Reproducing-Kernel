import NativeJointCompositionalChunk023

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof384 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.bound 5), (.bound 4), (.bound 3), (.bound 2), (.fst (.bound 1)), (.snd (.bound 1)), (.fst (.bound 0)), (.snd (.bound 0))] [] [] (.mul (.mul (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) [])) (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.mul (.mul (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))))))

theorem cAccepted384 : checkTyped inferRule cData32704 cData35303 cData35318 cProof384 = true :=
  by decide +kernel

def cProof385 : P :=
  (.impElim cData10476 cProof383 cProof384)

theorem cAccepted385 : checkTyped inferRule cData32704 cData35303 cData32865 cProof385 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData32704 cData35303 cData32865 cData35318 cData10476 cProof383 cProof384 (by rfl) cAccepted383 cAccepted384)

def cProof386 : P :=
  (.allIntro cProof385)

theorem cAccepted386 : checkTyped inferRule cData32703 cData34944 cData32866 cProof386 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32703 cData34944 (.prod .scalar .scalar) cData32865 cProof385 cAccepted385)

def cProof387 : P :=
  (.allIntro cProof386)

theorem cAccepted387 : checkTyped inferRule cData32702 cData34576 cData32867 cProof387 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32702 cData34576 (.prod .scalar .scalar) cData32866 cProof386 cAccepted386)

def cProof388 : P :=
  (.allIntro cProof387)

theorem cAccepted388 : checkTyped inferRule cData32631 cData34150 cData32868 cProof388 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32631 cData34150 .scalar cData32867 cProof387 cAccepted387)

def cProof389 : P :=
  (.allIntro cProof388)

theorem cAccepted389 : checkTyped inferRule cData32561 cData33724 cData32869 cProof389 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32561 cData33724 .scalar cData32868 cProof388 cAccepted388)

def cProof390 : P :=
  (.allIntro cProof389)

theorem cAccepted390 : checkTyped inferRule cData32492 cData33298 cData32870 cProof390 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32492 cData33298 .scalar cData32869 cProof389 cAccepted389)

def cProof391 : P :=
  (.allIntro cProof390)

theorem cAccepted391 : checkTyped inferRule cData28802 cData32326 cData32871 cProof391 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28802 cData32326 .scalar cData32870 cProof390 cAccepted390)

def cProof392 : P :=
  (.impElim cData10477 cProof382 cProof391)

theorem cAccepted392 : checkTyped inferRule cData28802 cData32326 cData32861 cProof392 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData32861 cData32871 cData10477 cProof382 cProof391 (by rfl) cAccepted382 cAccepted391)

def cData35320 : TypedTerm cData32704 cData4 :=
  (.neg cData35308)

def cData35321 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData35320)

def cData35322 : TypedTerm cData32704 cData4 :=
  (.mul cData35321 cData35321)

def cData35323 : TypedTerm cData32704 cData4 :=
  (.mul cData35322 cData35321)

def cData35324 : TypedTerm cData32704 cData4 :=
  (.inv cData35323)

def cData35325 : TypedTerm cData32704 cData4 :=
  (.neg cData35314)

def cData35326 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData35325)

def cData35327 : TypedTerm cData32704 cData4 :=
  (.mul cData35326 cData35326)

def cData35328 : TypedTerm cData32704 cData4 :=
  (.mul cData35327 cData35326)

def cData35329 : TypedTerm cData32704 cData4 :=
  (.inv cData35328)

def cData35330 : TypedFormula cData32704 :=
  (.eq cData35324 cData35329)

def cData35331 : TypedFormula cData32704 :=
  (.imp cData35330 cData32854)

def cProof393 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.ite (.boolean false) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.boolean false) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))

theorem cAccepted393 : checkTyped inferRule cData32704 cData35303 cData35331 cProof393 = true :=
  by decide +kernel

def cProof394 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.bound 5), (.bound 4), (.bound 3), (.bound 2), (.fst (.bound 1)), (.snd (.bound 1)), (.fst (.bound 0)), (.snd (.bound 0))] [] [] (.inv (.mul (.mul (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) [])))) (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))))))))

theorem cAccepted394 : checkTyped inferRule cData32704 cData35303 cData35330 cProof394 = true :=
  by decide +kernel

def cProof395 : P :=
  (.impElim cData10490 cProof393 cProof394)

theorem cAccepted395 : checkTyped inferRule cData32704 cData35303 cData32854 cProof395 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData32704 cData35303 cData32854 cData35330 cData10490 cProof393 cProof394 (by rfl) cAccepted393 cAccepted394)

def cProof396 : P :=
  (.allIntro cProof395)

theorem cAccepted396 : checkTyped inferRule cData32703 cData34944 cData32855 cProof396 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32703 cData34944 (.prod .scalar .scalar) cData32854 cProof395 cAccepted395)

def cProof397 : P :=
  (.allIntro cProof396)

theorem cAccepted397 : checkTyped inferRule cData32702 cData34576 cData32856 cProof397 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32702 cData34576 (.prod .scalar .scalar) cData32855 cProof396 cAccepted396)

def cProof398 : P :=
  (.allIntro cProof397)

theorem cAccepted398 : checkTyped inferRule cData32631 cData34150 cData32857 cProof398 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32631 cData34150 .scalar cData32856 cProof397 cAccepted397)

def cProof399 : P :=
  (.allIntro cProof398)

theorem cAccepted399 : checkTyped inferRule cData32561 cData33724 cData32858 cProof399 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32561 cData33724 .scalar cData32857 cProof398 cAccepted398)
end Concise.NativeJointCompositionalCertificate
