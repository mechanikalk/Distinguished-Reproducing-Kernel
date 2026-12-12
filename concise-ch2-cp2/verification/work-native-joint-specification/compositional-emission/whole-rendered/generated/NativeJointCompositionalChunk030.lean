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

theorem cAccepted480 : checkTyped inferRule cData1157 cData1165 cData1166 cProof480 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1157 cData1165 .scalar cData1176 cProof479 cAccepted479)

def cProof481 : P :=
  (.allIntro cProof480)

theorem cAccepted481 : checkTyped inferRule cData1147 cData1155 cData1156 cProof481 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1147 cData1155 .scalar cData1166 cProof480 cAccepted480)

def cProof482 : P :=
  (.allIntro cProof481)

theorem cAccepted482 : checkTyped inferRule cData1122 cData1130 cData1146 cProof482 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1122 cData1130 .scalar cData1156 cProof481 cAccepted481)

def cProof483 : P :=
  (.impElim cData358 cProof473 cProof482)

theorem cAccepted483 : checkTyped inferRule cData1122 cData1130 cData1144 cProof483 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1122 cData1130 cData1144 cData1146 cData358 cProof473 cProof482 (by rfl) cAccepted473 cAccepted482)

def cProof484 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.ite (.boolean false) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.boolean false) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))

theorem cAccepted484 : checkTyped inferRule cData1197 cData1205 cData1216 cProof484 = true :=
  by decide +kernel

def cProof485 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.bound 5), (.bound 4), (.bound 3), (.bound 2), (.fst (.bound 1)), (.snd (.bound 1)), (.fst (.bound 0)), (.snd (.bound 0))] [] [] (.inv (.mul (.mul (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) [])))) (.add (.refl .one) (.neg (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))))))))

theorem cAccepted485 : checkTyped inferRule cData1197 cData1205 cData1217 cProof485 = true :=
  by decide +kernel

def cProof486 : P :=
  (.impElim cData368 cProof484 cProof485)

theorem cAccepted486 : checkTyped inferRule cData1197 cData1205 cData1215 cProof486 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1197 cData1205 cData1215 cData1217 cData368 cProof484 cProof485 (by rfl) cAccepted484 cAccepted485)

def cProof487 : P :=
  (.allIntro cProof486)

theorem cAccepted487 : checkTyped inferRule cData1187 cData1195 cData1214 cProof487 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1187 cData1195 (.prod .scalar .scalar) cData1215 cProof486 cAccepted486)

def cProof488 : P :=
  (.allIntro cProof487)

theorem cAccepted488 : checkTyped inferRule cData1177 cData1185 cData1213 cProof488 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1177 cData1185 (.prod .scalar .scalar) cData1214 cProof487 cAccepted487)

def cProof489 : P :=
  (.allIntro cProof488)

theorem cAccepted489 : checkTyped inferRule cData1167 cData1175 cData1212 cProof489 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1167 cData1175 .scalar cData1213 cProof488 cAccepted488)

def cProof490 : P :=
  (.allIntro cProof489)

theorem cAccepted490 : checkTyped inferRule cData1157 cData1165 cData1211 cProof490 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1157 cData1165 .scalar cData1212 cProof489 cAccepted489)

def cProof491 : P :=
  (.allIntro cProof490)

theorem cAccepted491 : checkTyped inferRule cData1147 cData1155 cData1210 cProof491 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1147 cData1155 .scalar cData1211 cProof490 cAccepted490)

def cProof492 : P :=
  (.allIntro cProof491)

theorem cAccepted492 : checkTyped inferRule cData1122 cData1130 cData1209 cProof492 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData1122 cData1130 .scalar cData1210 cProof491 cAccepted491)

def cProof493 : P :=
  (.impElim cData369 cProof483 cProof492)

theorem cAccepted493 : checkTyped inferRule cData1122 cData1130 cData1143 cProof493 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1122 cData1130 cData1143 cData1209 cData369 cProof483 cProof492 (by rfl) cAccepted483 cAccepted492)

def cProof494 : P :=
  (.allElim .boolean cData374 cData375 cProof493)

theorem cAccepted494 : checkTyped inferRule cData1122 cData1130 cData1142 cProof494 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 .boolean cData374 cData375 cData1142 cData1219 cData1221 cData1220 cProof493 (by rfl) (by rfl) (by rfl) cAccepted493 (by rfl))

def cProof495 : P :=
  (.allElim .scalar cData379 cData380 cProof494)

theorem cAccepted495 : checkTyped inferRule cData1122 cData1130 cData1141 cProof495 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData1122 cData1130 .scalar cData379 cData380 cData1141 cData1222 cData1224 cData1223 cProof494 (by rfl) (by rfl) (by rfl) cAccepted494 (by rfl))
end Concise.NativeJointCompositionalCertificate
