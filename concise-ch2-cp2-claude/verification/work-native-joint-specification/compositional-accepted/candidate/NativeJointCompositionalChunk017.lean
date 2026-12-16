import NativeJointCompositionalChunk016

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData22016 : Σ a, TypedTerm cData17146 a :=
  ⟨.scalar, cData17257⟩

def cData22017 : Term :=
  (.fst (.snd (.bound 3)))

def cProof272 : P :=
  (.eqTrans cData22017 cProof266 cProof271)

theorem cAccepted272 : checkTyped inferRule cData17146 cData21990 cData22010 cProof272 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData17146 cData21990 .scalar cData17254 cData17378 cData17257 cData22017 cData22016 cProof266 cProof271 (by rfl) (by rfl) cAccepted266 cAccepted271)

def cData22018 : TypedFormula cData17146 :=
  (.eq cData17259 cData17380)

def cData22019 : TypedFormula cData17146 :=
  (.eq cData17260 cData17381)

def cProof273 : P :=
  (.hyp 1)

theorem cAccepted273 : checkTyped inferRule cData17146 cData21990 cData17370 cProof273 = true :=
  by decide +kernel

def cProof274 : P :=
  (.conjRight cData21999 cProof273)

theorem cAccepted274 : checkTyped inferRule cData17146 cData21990 cData17369 cProof274 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData17146 cData21990 cData17369 cData17249 cData21999 cProof273 (by rfl) cAccepted273)

def cProof275 : P :=
  (.conjRight cData22011 cProof274)

theorem cAccepted275 : checkTyped inferRule cData17146 cData21990 cData17368 cProof275 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData17146 cData21990 cData17368 cData17252 cData22011 cProof274 (by rfl) cAccepted274)

def cData22020 : Formula :=
  (.eq (.fst (.snd (.snd (.bound 1)))) (.fst (.snd (.bound 3))))

def cProof276 : P :=
  (.conjRight cData22020 cProof275)

theorem cAccepted276 : checkTyped inferRule cData17146 cData21990 cData17367 cProof276 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData17146 cData21990 cData17367 cData17258 cData22020 cProof275 (by rfl) cAccepted275)

def cData22021 : Formula :=
  (.all .index (.all (.list (.prod .scalar (.prod .scalar .scalar))) (.imp (.eq (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))) (.eq (.app (.snd (.snd (.snd (.snd (.bound 3))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))))))))))))

def cProof277 : P :=
  (.conjLeft cData22021 cProof276)

theorem cAccepted277 : checkTyped inferRule cData17146 cData21990 cData17298 cProof277 = true :=
  (NativeJointStructuralComposition.conjLeft inferRule cData17146 cData21990 cData17298 cData17366 cData22021 cProof276 (by rfl) cAccepted276)

def cData22022 : TypedFormula cData17146 :=
  (.eq cData17297 cData17381)

def cProof278 : P :=
  (.hyp 0)

theorem cAccepted278 : checkTyped inferRule cData17146 cData21990 cData17396 cProof278 = true :=
  by decide +kernel

def cProof279 : P :=
  (.conjRight cData22003 cProof278)

theorem cAccepted279 : checkTyped inferRule cData17146 cData21990 cData17395 cProof279 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData17146 cData21990 cData17395 cData17373 cData22003 cProof278 (by rfl) cAccepted278)

def cProof280 : P :=
  (.conjRight cData22014 cProof279)

theorem cAccepted280 : checkTyped inferRule cData17146 cData21990 cData17394 cProof280 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData17146 cData21990 cData17394 cData17376 cData22014 cProof279 (by rfl) cAccepted279)

def cData22023 : Formula :=
  (.eq (.fst (.snd (.snd (.bound 0)))) (.fst (.snd (.bound 3))))

def cProof281 : P :=
  (.conjRight cData22023 cProof280)

theorem cAccepted281 : checkTyped inferRule cData17146 cData21990 cData17393 cProof281 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData17146 cData21990 cData17393 cData17379 cData22023 cProof280 (by rfl) cAccepted280)

def cData22024 : Formula :=
  (.all .index (.all (.list (.prod .scalar (.prod .scalar .scalar))) (.imp (.eq (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))) (.eq (.app (.snd (.snd (.snd (.snd (.bound 2))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 6)))) (.neg (.mul (.fst (.bound 6)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 6)))) (.neg (.mul (.snd (.bound 6)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))))))))))))

def cProof282 : P :=
  (.conjLeft cData22024 cProof281)

theorem cAccepted282 : checkTyped inferRule cData17146 cData21990 cData17382 cProof282 = true :=
  (NativeJointStructuralComposition.conjLeft inferRule cData17146 cData21990 cData17382 cData17392 cData22024 cProof281 (by rfl) cAccepted281)

def cProof283 : P :=
  (.eqSymm cProof282)

theorem cAccepted283 : checkTyped inferRule cData17146 cData21990 cData22022 cProof283 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData17146 cData21990 cData17297 cData17381 cProof282 cAccepted282)

def cData22025 : Σ a, TypedTerm cData17146 a :=
  ⟨(.prod .scalar .scalar), cData17297⟩

def cData22026 : Term :=
  (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))))

def cProof284 : P :=
  (.eqTrans cData22026 cProof277 cProof283)

theorem cAccepted284 : checkTyped inferRule cData17146 cData21990 cData22019 cProof284 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData17146 cData21990 (.prod .scalar .scalar) cData17260 cData17381 cData17297 cData22026 cData22025 cProof277 cProof283 (by rfl) (by rfl) cAccepted277 cAccepted283)

def cData22027 : TypedTerm cData17146 cData9 :=
  (.snd cData17259)

def cData22028 : TypedTerm cData17146 cData9 :=
  (.snd cData17380)

def cData22029 : TypedFormula cData17146 :=
  (.eq cData22027 cData22028)

def cData22030 : TypedTerm cData17147 cData105 :=
  (.bound (.succ .zero))

def cData22031 : TypedTerm cData17147 cData7 :=
  (.fst cData22030)

def cData22032 : List Ty :=
  [cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22033 : List Ty :=
  [cData5, cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22034 : TypedTerm cData22033 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData22035 : TypedTerm cData22033 cData7 :=
  (.fst cData22034)

def cData22036 : TypedTerm cData22033 cData11 :=
  (.snd cData22034)

def cData22037 : TypedTerm cData22033 cData10 :=
  (.snd cData22036)

def cData22038 : TypedTerm cData22033 cData5 :=
  (.fst cData22037)

def cData22039 : TypedTerm cData22033 cData4 :=
  (.fst cData22038)

def cData22040 : TypedTerm cData22033 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData22041 : TypedTerm cData22033 cData4 :=
  (.fst cData22040)

def cData22042 : TypedTerm cData22033 cData4 :=
  (.star cData22041)

def cData22043 : TypedTerm cData22033 cData4 :=
  (.mul cData22039 cData22042)

def cData22044 : TypedTerm cData22033 cData4 :=
  (.star cData22039)

def cData22045 : TypedTerm cData22033 cData4 :=
  (.mul cData22041 cData22044)

def cData22046 : TypedTerm cData22033 cData4 :=
  (.neg cData22045)

def cData22047 : TypedTerm cData22033 cData4 :=
  (.add cData22043 cData22046)

def cData22048 : TypedTerm cData22033 cData4 :=
  (.snd cData22038)

def cData22049 : TypedTerm cData22033 cData4 :=
  (.snd cData22040)

def cData22050 : TypedTerm cData22033 cData4 :=
  (.star cData22049)

def cData22051 : TypedTerm cData22033 cData4 :=
  (.mul cData22048 cData22050)

def cData22052 : TypedTerm cData22033 cData4 :=
  (.star cData22048)

def cData22053 : TypedTerm cData22033 cData4 :=
  (.mul cData22049 cData22052)

def cData22054 : TypedTerm cData22033 cData4 :=
  (.neg cData22053)

def cData22055 : TypedTerm cData22033 cData4 :=
  (.add cData22051 cData22054)

def cData22056 : TypedTerm cData22033 cData4 :=
  (.add cData22047 cData22055)

def cData22057 : TypedTerm cData22033 cData4 :=
  (.add cData22047 cData22056)

def cData22058 : TypedTerm cData22033 cData5 :=
  (.bound (.succ .zero))

def cData22059 : TypedTerm cData22033 cData4 :=
  (.fst cData22058)

def cData22060 : TypedTerm cData22033 cData4 :=
  (.mul cData22057 cData22059)

def cData22061 : TypedTerm cData22033 cData4 :=
  (.mul cData22039 cData22050)

def cData22062 : TypedTerm cData22033 cData4 :=
  (.mul cData22041 cData22052)

def cData22063 : TypedTerm cData22033 cData4 :=
  (.neg cData22062)

def cData22064 : TypedTerm cData22033 cData4 :=
  (.add cData22061 cData22063)

def cData22065 : TypedTerm cData22033 cData4 :=
  (.snd cData22058)

def cData22066 : TypedTerm cData22033 cData4 :=
  (.mul cData22064 cData22065)

def cData22067 : TypedTerm cData22033 cData4 :=
  (.add cData22060 cData22066)

def cData22068 : TypedTerm cData22033 cData4 :=
  (.mul cData22048 cData22042)

def cData22069 : TypedTerm cData22033 cData4 :=
  (.mul cData22049 cData22044)

def cData22070 : TypedTerm cData22033 cData4 :=
  (.neg cData22069)

def cData22071 : TypedTerm cData22033 cData4 :=
  (.add cData22068 cData22070)

def cData22072 : TypedTerm cData22033 cData4 :=
  (.mul cData22071 cData22059)

def cData22073 : TypedTerm cData22033 cData4 :=
  (.add cData22055 cData22056)

def cData22074 : TypedTerm cData22033 cData4 :=
  (.mul cData22073 cData22065)

def cData22075 : TypedTerm cData22033 cData4 :=
  (.add cData22072 cData22074)

def cData22076 : TypedTerm cData22033 cData5 :=
  (.pair cData22067 cData22075)

def cData22077 : TypedTerm cData22033 cData6 :=
  (.app cData22035 cData22076)

def cData22078 : TypedTerm cData22033 cData5 :=
  (.bound .zero)

def cData22079 : TypedTerm cData22033 cData4 :=
  (.fst cData22078)

def cData22080 : TypedTerm cData22033 cData4 :=
  (.mul cData22057 cData22079)

def cData22081 : TypedTerm cData22033 cData4 :=
  (.snd cData22078)

def cData22082 : TypedTerm cData22033 cData4 :=
  (.mul cData22064 cData22081)

def cData22083 : TypedTerm cData22033 cData4 :=
  (.add cData22080 cData22082)

def cData22084 : TypedTerm cData22033 cData4 :=
  (.mul cData22071 cData22079)

def cData22085 : TypedTerm cData22033 cData4 :=
  (.mul cData22073 cData22081)

def cData22086 : TypedTerm cData22033 cData4 :=
  (.add cData22084 cData22085)

def cData22087 : TypedTerm cData22033 cData5 :=
  (.pair cData22083 cData22086)

def cData22088 : TypedTerm cData22033 cData4 :=
  (.app cData22077 cData22087)

def cData22089 : TypedTerm cData22032 cData6 :=
  (.lam cData22088)

def cData22090 : TypedTerm cData17147 cData7 :=
  (.lam cData22089)

def cData22091 : TypedFormula cData17147 :=
  (.eq cData22031 cData22090)

def cData22092 : TypedTerm cData17147 cData12 :=
  (.snd cData22030)

def cData22093 : TypedTerm cData17147 cData7 :=
  (.fst cData22092)

def cData22094 : TypedFormula cData17147 :=
  (.eq cData22093 cData22031)

def cData22095 : TypedTerm cData17147 cData11 :=
  (.snd cData22092)

def cData22096 : TypedTerm cData17147 cData4 :=
  (.fst cData22095)

def cData22097 : TypedTerm cData17147 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData22098 : TypedTerm cData17147 cData11 :=
  (.snd cData22097)

def cData22099 : TypedTerm cData17147 cData4 :=
  (.fst cData22098)

def cData22100 : TypedFormula cData17147 :=
  (.eq cData22096 cData22099)

def cData22101 : TypedTerm cData17147 cData10 :=
  (.snd cData22095)

def cData22102 : TypedTerm cData17147 cData5 :=
  (.fst cData22101)

def cData22103 : TypedTerm cData17147 cData10 :=
  (.snd cData22098)

def cData22104 : TypedTerm cData17147 cData5 :=
  (.fst cData22103)

def cData22105 : TypedTerm cData17147 cData4 :=
  (.fst cData22104)

def cData22106 : TypedTerm cData17147 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData22107 : TypedTerm cData17147 cData4 :=
  (.fst cData22106)

def cData22108 : TypedTerm cData17147 cData4 :=
  (.star cData22107)

def cData22109 : TypedTerm cData17147 cData4 :=
  (.mul cData22105 cData22108)

def cData22110 : TypedTerm cData17147 cData4 :=
  (.star cData22105)

def cData22111 : TypedTerm cData17147 cData4 :=
  (.mul cData22107 cData22110)

def cData22112 : TypedTerm cData17147 cData4 :=
  (.neg cData22111)

def cData22113 : TypedTerm cData17147 cData4 :=
  (.add cData22109 cData22112)

def cData22114 : TypedTerm cData17147 cData4 :=
  (.snd cData22104)

def cData22115 : TypedTerm cData17147 cData4 :=
  (.snd cData22106)

def cData22116 : TypedTerm cData17147 cData4 :=
  (.star cData22115)

def cData22117 : TypedTerm cData17147 cData4 :=
  (.mul cData22114 cData22116)

def cData22118 : TypedTerm cData17147 cData4 :=
  (.star cData22114)

def cData22119 : TypedTerm cData17147 cData4 :=
  (.mul cData22115 cData22118)

def cData22120 : TypedTerm cData17147 cData4 :=
  (.neg cData22119)

def cData22121 : TypedTerm cData17147 cData4 :=
  (.add cData22117 cData22120)

def cData22122 : TypedTerm cData17147 cData4 :=
  (.add cData22113 cData22121)

def cData22123 : TypedTerm cData17147 cData4 :=
  (.add cData22113 cData22122)

def cData22124 : TypedTerm cData17147 cData4 :=
  (.mul cData22123 cData22105)

def cData22125 : TypedTerm cData17147 cData4 :=
  (.mul cData22105 cData22116)

def cData22126 : TypedTerm cData17147 cData4 :=
  (.mul cData22107 cData22118)

def cData22127 : TypedTerm cData17147 cData4 :=
  (.neg cData22126)

def cData22128 : TypedTerm cData17147 cData4 :=
  (.add cData22125 cData22127)

def cData22129 : TypedTerm cData17147 cData4 :=
  (.mul cData22128 cData22114)

def cData22130 : TypedTerm cData17147 cData4 :=
  (.add cData22124 cData22129)

def cData22131 : TypedTerm cData17147 cData4 :=
  (.mul cData22114 cData22108)

def cData22132 : TypedTerm cData17147 cData4 :=
  (.mul cData22115 cData22110)

def cData22133 : TypedTerm cData17147 cData4 :=
  (.neg cData22132)

def cData22134 : TypedTerm cData17147 cData4 :=
  (.add cData22131 cData22133)

def cData22135 : TypedTerm cData17147 cData4 :=
  (.mul cData22134 cData22105)

def cData22136 : TypedTerm cData17147 cData4 :=
  (.add cData22121 cData22122)

def cData22137 : TypedTerm cData17147 cData4 :=
  (.mul cData22136 cData22114)

def cData22138 : TypedTerm cData17147 cData4 :=
  (.add cData22135 cData22137)

def cData22139 : TypedTerm cData17147 cData5 :=
  (.pair cData22130 cData22138)

def cData22140 : TypedFormula cData17147 :=
  (.eq cData22102 cData22139)

def cData22141 : List Ty :=
  [cData8, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22142 : List Ty :=
  [cData16, cData8, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22143 : TypedTerm cData22142 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData22144 : TypedTerm cData22142 cData11 :=
  (.snd cData22143)

def cData22145 : TypedTerm cData22142 cData10 :=
  (.snd cData22144)

def cData22146 : TypedTerm cData22142 cData9 :=
  (.snd cData22145)

def cData22147 : TypedTerm cData22142 cData8 :=
  (.bound (.succ .zero))

def cData22148 : TypedTerm cData22142 cData6 :=
  (.app cData22146 cData22147)

def cData22149 : List Ty :=
  [cData5, cData16, cData8, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22150 : TypedTerm cData22149 cData16 :=
  (.bound (.succ .zero))

def cData22151 : List Ty :=
  [cData15, cData5, cData16, cData8, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22152 : TypedTerm cData22151 cData15 :=
  (.bound .zero)

def cData22153 : TypedTerm cData22151 cData4 :=
  (.fst cData22152)

def cData22154 : TypedTerm cData22151 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData22155 : TypedTerm cData22151 cData4 :=
  .one

def cData22156 : TypedTerm cData22151 cData5 :=
  (.bound (.succ .zero))

def cData22157 : TypedTerm cData22151 cData4 :=
  (.fst cData22156)

def cData22158 : TypedTerm cData22151 cData5 :=
  (.snd cData22152)

def cData22159 : TypedTerm cData22151 cData4 :=
  (.fst cData22158)

def cData22160 : TypedTerm cData22151 cData4 :=
  (.star cData22159)

def cData22161 : TypedTerm cData22151 cData4 :=
  (.mul cData22157 cData22160)

def cData22162 : TypedTerm cData22151 cData4 :=
  (.snd cData22156)

def cData22163 : TypedTerm cData22151 cData4 :=
  (.snd cData22158)

def cData22164 : TypedTerm cData22151 cData4 :=
  (.star cData22163)

def cData22165 : TypedTerm cData22151 cData4 :=
  (.mul cData22162 cData22164)

def cData22166 : TypedTerm cData22151 cData4 :=
  (.add cData22161 cData22165)

def cData22167 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22166)

def cData22168 : TypedTerm cData22151 cData4 :=
  (.mul cData22167 cData22167)

def cData22169 : TypedTerm cData22151 cData4 :=
  (.mul cData22168 cData22167)

def cData22170 : TypedTerm cData22151 cData4 :=
  (.neg cData22166)

def cData22171 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22170)

def cData22172 : TypedTerm cData22151 cData4 :=
  (.mul cData22171 cData22171)

def cData22173 : TypedTerm cData22151 cData4 :=
  (.mul cData22172 cData22171)

def cData22174 : TypedTerm cData22151 cData4 :=
  (.inv cData22173)

def cData22175 : TypedTerm cData22151 cData4 :=
  (.ite cData22154 cData22169 cData22174)

def cData22176 : TypedTerm cData22151 cData4 :=
  (.mul cData22153 cData22175)

def cData22177 : TypedTerm cData22149 cData4 :=
  (.sum cData22150 cData22176)

def cData22178 : TypedTerm cData22142 cData6 :=
  (.lam cData22177)

def cData22179 : TypedFormula cData22142 :=
  (.eq cData22148 cData22178)

def cData22180 : TypedTerm cData22142 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData22181 : TypedTerm cData22142 cData12 :=
  (.snd cData22180)

def cData22182 : TypedTerm cData22142 cData11 :=
  (.snd cData22181)

def cData22183 : TypedTerm cData22142 cData10 :=
  (.snd cData22182)

def cData22184 : TypedTerm cData22142 cData9 :=
  (.snd cData22183)

def cData22185 : TypedTerm cData22142 cData6 :=
  (.app cData22184 cData22147)

def cData22186 : TypedTerm cData22151 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData22187 : TypedTerm cData22151 cData11 :=
  (.snd cData22186)

def cData22188 : TypedTerm cData22151 cData10 :=
  (.snd cData22187)

def cData22189 : TypedTerm cData22151 cData5 :=
  (.fst cData22188)

def cData22190 : TypedTerm cData22151 cData4 :=
  (.fst cData22189)

def cData22191 : TypedTerm cData22151 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData22192 : TypedTerm cData22151 cData4 :=
  (.fst cData22191)

def cData22193 : TypedTerm cData22151 cData4 :=
  (.star cData22192)

def cData22194 : TypedTerm cData22151 cData4 :=
  (.mul cData22190 cData22193)

def cData22195 : TypedTerm cData22151 cData4 :=
  (.star cData22190)

def cData22196 : TypedTerm cData22151 cData4 :=
  (.mul cData22192 cData22195)

def cData22197 : TypedTerm cData22151 cData4 :=
  (.neg cData22196)

def cData22198 : TypedTerm cData22151 cData4 :=
  (.add cData22194 cData22197)

def cData22199 : TypedTerm cData22151 cData4 :=
  (.snd cData22189)

def cData22200 : TypedTerm cData22151 cData4 :=
  (.snd cData22191)

def cData22201 : TypedTerm cData22151 cData4 :=
  (.star cData22200)

def cData22202 : TypedTerm cData22151 cData4 :=
  (.mul cData22199 cData22201)

def cData22203 : TypedTerm cData22151 cData4 :=
  (.star cData22199)

def cData22204 : TypedTerm cData22151 cData4 :=
  (.mul cData22200 cData22203)

def cData22205 : TypedTerm cData22151 cData4 :=
  (.neg cData22204)

def cData22206 : TypedTerm cData22151 cData4 :=
  (.add cData22202 cData22205)

def cData22207 : TypedTerm cData22151 cData4 :=
  (.add cData22198 cData22206)

def cData22208 : TypedTerm cData22151 cData4 :=
  (.add cData22198 cData22207)

def cData22209 : TypedTerm cData22151 cData4 :=
  (.mul cData22208 cData22159)

def cData22210 : TypedTerm cData22151 cData4 :=
  (.mul cData22190 cData22201)

def cData22211 : TypedTerm cData22151 cData4 :=
  (.mul cData22192 cData22203)

def cData22212 : TypedTerm cData22151 cData4 :=
  (.neg cData22211)

def cData22213 : TypedTerm cData22151 cData4 :=
  (.add cData22210 cData22212)

def cData22214 : TypedTerm cData22151 cData4 :=
  (.mul cData22213 cData22163)

def cData22215 : TypedTerm cData22151 cData4 :=
  (.add cData22209 cData22214)

def cData22216 : TypedTerm cData22151 cData4 :=
  (.mul cData22199 cData22193)

def cData22217 : TypedTerm cData22151 cData4 :=
  (.mul cData22200 cData22195)

def cData22218 : TypedTerm cData22151 cData4 :=
  (.neg cData22217)

def cData22219 : TypedTerm cData22151 cData4 :=
  (.add cData22216 cData22218)

def cData22220 : TypedTerm cData22151 cData4 :=
  (.mul cData22219 cData22159)

def cData22221 : TypedTerm cData22151 cData4 :=
  (.add cData22206 cData22207)

def cData22222 : TypedTerm cData22151 cData4 :=
  (.mul cData22221 cData22163)

def cData22223 : TypedTerm cData22151 cData4 :=
  (.add cData22220 cData22222)

def cData22224 : TypedTerm cData22151 cData5 :=
  (.pair cData22215 cData22223)

def cData22225 : TypedTerm cData22151 cData4 :=
  (.fst cData22224)

def cData22226 : TypedTerm cData22151 cData4 :=
  (.star cData22225)

def cData22227 : TypedTerm cData22151 cData4 :=
  (.mul cData22157 cData22226)

def cData22228 : TypedTerm cData22151 cData4 :=
  (.snd cData22224)

def cData22229 : TypedTerm cData22151 cData4 :=
  (.star cData22228)

def cData22230 : TypedTerm cData22151 cData4 :=
  (.mul cData22162 cData22229)

def cData22231 : TypedTerm cData22151 cData4 :=
  (.add cData22227 cData22230)

def cData22232 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22231)

def cData22233 : TypedTerm cData22151 cData4 :=
  (.mul cData22232 cData22232)

def cData22234 : TypedTerm cData22151 cData4 :=
  (.mul cData22233 cData22232)

def cData22235 : TypedTerm cData22151 cData4 :=
  (.neg cData22231)

def cData22236 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22235)

def cData22237 : TypedTerm cData22151 cData4 :=
  (.mul cData22236 cData22236)

def cData22238 : TypedTerm cData22151 cData4 :=
  (.mul cData22237 cData22236)

def cData22239 : TypedTerm cData22151 cData4 :=
  (.inv cData22238)

def cData22240 : TypedTerm cData22151 cData4 :=
  (.ite cData22154 cData22234 cData22239)

def cData22241 : TypedTerm cData22151 cData4 :=
  (.mul cData22153 cData22240)

def cData22242 : TypedTerm cData22149 cData4 :=
  (.sum cData22150 cData22241)

def cData22243 : TypedTerm cData22142 cData6 :=
  (.lam cData22242)

def cData22244 : TypedFormula cData22142 :=
  (.eq cData22185 cData22243)

def cData22245 : TypedFormula cData22142 :=
  (.imp cData22179 cData22244)

def cData22246 : TypedFormula cData22141 :=
  (.all cData16 cData22245)

def cData22247 : TypedFormula cData17147 :=
  (.all cData8 cData22246)

def cData22248 : TypedFormula cData17147 :=
  (.conj cData22140 cData22247)

def cData22249 : TypedFormula cData17147 :=
  (.conj cData22100 cData22248)

def cData22250 : TypedFormula cData17147 :=
  (.conj cData22094 cData22249)

def cData22251 : TypedFormula cData17147 :=
  (.conj cData22091 cData22250)

def cData22252 : TypedTerm cData17147 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData22253 : TypedTerm cData17147 cData7 :=
  (.fst cData22252)

def cData22254 : TypedFormula cData17147 :=
  (.eq cData22253 cData22090)

def cData22255 : TypedTerm cData17147 cData12 :=
  (.snd cData22252)

def cData22256 : TypedTerm cData17147 cData7 :=
  (.fst cData22255)

def cData22257 : TypedFormula cData17147 :=
  (.eq cData22256 cData22253)

def cData22258 : TypedTerm cData17147 cData11 :=
  (.snd cData22255)

def cData22259 : TypedTerm cData17147 cData4 :=
  (.fst cData22258)

def cData22260 : TypedFormula cData17147 :=
  (.eq cData22259 cData22099)

def cData22261 : TypedTerm cData17147 cData10 :=
  (.snd cData22258)

def cData22262 : TypedTerm cData17147 cData5 :=
  (.fst cData22261)

def cData22263 : TypedFormula cData17147 :=
  (.eq cData22262 cData22139)

def cData22264 : TypedTerm cData22142 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData22265 : TypedTerm cData22142 cData12 :=
  (.snd cData22264)

def cData22266 : TypedTerm cData22142 cData11 :=
  (.snd cData22265)

def cData22267 : TypedTerm cData22142 cData10 :=
  (.snd cData22266)

def cData22268 : TypedTerm cData22142 cData9 :=
  (.snd cData22267)

def cData22269 : TypedTerm cData22142 cData6 :=
  (.app cData22268 cData22147)

def cData22270 : TypedFormula cData22142 :=
  (.eq cData22269 cData22243)

def cData22271 : TypedFormula cData22142 :=
  (.imp cData22179 cData22270)

def cData22272 : TypedFormula cData22141 :=
  (.all cData16 cData22271)

def cData22273 : TypedFormula cData17147 :=
  (.all cData8 cData22272)

def cData22274 : TypedFormula cData17147 :=
  (.conj cData22263 cData22273)

def cData22275 : TypedFormula cData17147 :=
  (.conj cData22260 cData22274)

def cData22276 : TypedFormula cData17147 :=
  (.conj cData22257 cData22275)

def cData22277 : TypedFormula cData17147 :=
  (.conj cData22254 cData22276)

def cData22278 : TypedFormula cData22141 :=
  (.ex cData16 cData22179)

def cData22279 : TypedFormula cData17147 :=
  (.all cData8 cData22278)

def cData22280 : TypedTerm cData17147 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData22281 : TypedTerm cData17147 cData11 :=
  (.snd cData22280)

def cData22282 : TypedTerm cData17147 cData10 :=
  (.snd cData22281)

def cData22283 : TypedTerm cData17147 cData5 :=
  (.fst cData22282)

def cData22284 : TypedTerm cData17147 cData4 :=
  (.fst cData22283)

def cData22285 : TypedTerm cData17147 cData4 :=
  (.star cData22284)

def cData22286 : TypedTerm cData17147 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData22287 : TypedTerm cData17147 cData4 :=
  (.fst cData22286)

def cData22288 : TypedTerm cData17147 cData4 :=
  (.mul cData22285 cData22287)

def cData22289 : TypedTerm cData17147 cData4 :=
  (.snd cData22283)

def cData22290 : TypedTerm cData17147 cData4 :=
  (.star cData22289)

def cData22291 : TypedTerm cData17147 cData4 :=
  (.snd cData22286)

def cData22292 : TypedTerm cData17147 cData4 :=
  (.mul cData22290 cData22291)

def cData22293 : TypedTerm cData17147 cData4 :=
  (.add cData22288 cData22292)

def cData22294 : TypedTerm cData17147 cData4 :=
  .zero

def cData22295 : TypedFormula cData17147 :=
  (.eq cData22293 cData22294)

def cData22296 : TypedTerm cData17147 cData4 :=
  (.mul cData22284 cData22291)

def cData22297 : TypedTerm cData17147 cData4 :=
  (.mul cData22289 cData22287)

def cData22298 : TypedTerm cData17147 cData4 :=
  (.neg cData22297)

def cData22299 : TypedTerm cData17147 cData4 :=
  (.add cData22296 cData22298)

def cData22300 : TypedTerm cData17147 cData4 :=
  (.fst cData22281)

def cData22301 : TypedFormula cData17147 :=
  (.eq cData22299 cData22300)

def cData22302 : TypedFormula cData17147 :=
  (.conj cData22295 cData22301)

def cData22303 : TypedTerm cData17147 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData22304 : TypedTerm cData17147 cData7 :=
  (.fst cData22303)

def cData22305 : TypedTerm cData22033 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData22306 : TypedTerm cData22033 cData7 :=
  (.fst cData22305)

def cData22307 : TypedTerm cData22033 cData11 :=
  (.snd cData22305)

def cData22308 : TypedTerm cData22033 cData10 :=
  (.snd cData22307)

def cData22309 : TypedTerm cData22033 cData5 :=
  (.fst cData22308)

def cData22310 : TypedTerm cData22033 cData4 :=
  (.fst cData22309)

def cData22311 : TypedTerm cData22033 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData22312 : TypedTerm cData22033 cData4 :=
  (.fst cData22311)

def cData22313 : TypedTerm cData22033 cData4 :=
  (.star cData22312)

def cData22314 : TypedTerm cData22033 cData4 :=
  (.mul cData22310 cData22313)

def cData22315 : TypedTerm cData22033 cData4 :=
  (.star cData22310)

def cData22316 : TypedTerm cData22033 cData4 :=
  (.mul cData22312 cData22315)

def cData22317 : TypedTerm cData22033 cData4 :=
  (.neg cData22316)

def cData22318 : TypedTerm cData22033 cData4 :=
  (.add cData22314 cData22317)

def cData22319 : TypedTerm cData22033 cData4 :=
  (.snd cData22309)

def cData22320 : TypedTerm cData22033 cData4 :=
  (.snd cData22311)

def cData22321 : TypedTerm cData22033 cData4 :=
  (.star cData22320)

def cData22322 : TypedTerm cData22033 cData4 :=
  (.mul cData22319 cData22321)

def cData22323 : TypedTerm cData22033 cData4 :=
  (.star cData22319)

def cData22324 : TypedTerm cData22033 cData4 :=
  (.mul cData22320 cData22323)

def cData22325 : TypedTerm cData22033 cData4 :=
  (.neg cData22324)

def cData22326 : TypedTerm cData22033 cData4 :=
  (.add cData22322 cData22325)

def cData22327 : TypedTerm cData22033 cData4 :=
  (.add cData22318 cData22326)

def cData22328 : TypedTerm cData22033 cData4 :=
  (.add cData22318 cData22327)

def cData22329 : TypedTerm cData22033 cData4 :=
  (.mul cData22328 cData22059)

def cData22330 : TypedTerm cData22033 cData4 :=
  (.mul cData22310 cData22321)

def cData22331 : TypedTerm cData22033 cData4 :=
  (.mul cData22312 cData22323)

def cData22332 : TypedTerm cData22033 cData4 :=
  (.neg cData22331)

def cData22333 : TypedTerm cData22033 cData4 :=
  (.add cData22330 cData22332)

def cData22334 : TypedTerm cData22033 cData4 :=
  (.mul cData22333 cData22065)

def cData22335 : TypedTerm cData22033 cData4 :=
  (.add cData22329 cData22334)

def cData22336 : TypedTerm cData22033 cData4 :=
  (.mul cData22319 cData22313)

def cData22337 : TypedTerm cData22033 cData4 :=
  (.mul cData22320 cData22315)

def cData22338 : TypedTerm cData22033 cData4 :=
  (.neg cData22337)

def cData22339 : TypedTerm cData22033 cData4 :=
  (.add cData22336 cData22338)

def cData22340 : TypedTerm cData22033 cData4 :=
  (.mul cData22339 cData22059)

def cData22341 : TypedTerm cData22033 cData4 :=
  (.add cData22326 cData22327)

def cData22342 : TypedTerm cData22033 cData4 :=
  (.mul cData22341 cData22065)

def cData22343 : TypedTerm cData22033 cData4 :=
  (.add cData22340 cData22342)

def cData22344 : TypedTerm cData22033 cData5 :=
  (.pair cData22335 cData22343)

def cData22345 : TypedTerm cData22033 cData6 :=
  (.app cData22306 cData22344)

def cData22346 : TypedTerm cData22033 cData4 :=
  (.mul cData22328 cData22079)

def cData22347 : TypedTerm cData22033 cData4 :=
  (.mul cData22333 cData22081)

def cData22348 : TypedTerm cData22033 cData4 :=
  (.add cData22346 cData22347)

def cData22349 : TypedTerm cData22033 cData4 :=
  (.mul cData22339 cData22079)

def cData22350 : TypedTerm cData22033 cData4 :=
  (.mul cData22341 cData22081)

def cData22351 : TypedTerm cData22033 cData4 :=
  (.add cData22349 cData22350)

def cData22352 : TypedTerm cData22033 cData5 :=
  (.pair cData22348 cData22351)

def cData22353 : TypedTerm cData22033 cData4 :=
  (.app cData22345 cData22352)

def cData22354 : TypedTerm cData22032 cData6 :=
  (.lam cData22353)

def cData22355 : TypedTerm cData17147 cData7 :=
  (.lam cData22354)

def cData22356 : TypedFormula cData17147 :=
  (.eq cData22304 cData22355)

def cData22357 : TypedTerm cData17147 cData12 :=
  (.snd cData22303)

def cData22358 : TypedTerm cData17147 cData7 :=
  (.fst cData22357)

def cData22359 : TypedFormula cData17147 :=
  (.eq cData22358 cData22304)

def cData22360 : TypedTerm cData17147 cData11 :=
  (.snd cData22357)

def cData22361 : TypedTerm cData17147 cData4 :=
  (.fst cData22360)

def cData22362 : TypedFormula cData17147 :=
  (.eq cData22361 cData22300)

def cData22363 : TypedTerm cData17147 cData10 :=
  (.snd cData22360)

def cData22364 : TypedTerm cData17147 cData5 :=
  (.fst cData22363)

def cData22365 : TypedTerm cData17147 cData4 :=
  (.star cData22287)

def cData22366 : TypedTerm cData17147 cData4 :=
  (.mul cData22284 cData22365)

def cData22367 : TypedTerm cData17147 cData4 :=
  (.mul cData22287 cData22285)

def cData22368 : TypedTerm cData17147 cData4 :=
  (.neg cData22367)

def cData22369 : TypedTerm cData17147 cData4 :=
  (.add cData22366 cData22368)

def cData22370 : TypedTerm cData17147 cData4 :=
  (.star cData22291)

def cData22371 : TypedTerm cData17147 cData4 :=
  (.mul cData22289 cData22370)

def cData22372 : TypedTerm cData17147 cData4 :=
  (.mul cData22291 cData22290)

def cData22373 : TypedTerm cData17147 cData4 :=
  (.neg cData22372)

def cData22374 : TypedTerm cData17147 cData4 :=
  (.add cData22371 cData22373)

def cData22375 : TypedTerm cData17147 cData4 :=
  (.add cData22369 cData22374)

def cData22376 : TypedTerm cData17147 cData4 :=
  (.add cData22369 cData22375)

def cData22377 : TypedTerm cData17147 cData4 :=
  (.mul cData22376 cData22284)

def cData22378 : TypedTerm cData17147 cData4 :=
  (.mul cData22284 cData22370)

def cData22379 : TypedTerm cData17147 cData4 :=
  (.mul cData22287 cData22290)

def cData22380 : TypedTerm cData17147 cData4 :=
  (.neg cData22379)

def cData22381 : TypedTerm cData17147 cData4 :=
  (.add cData22378 cData22380)

def cData22382 : TypedTerm cData17147 cData4 :=
  (.mul cData22381 cData22289)

def cData22383 : TypedTerm cData17147 cData4 :=
  (.add cData22377 cData22382)

def cData22384 : TypedTerm cData17147 cData4 :=
  (.mul cData22289 cData22365)

def cData22385 : TypedTerm cData17147 cData4 :=
  (.mul cData22291 cData22285)

def cData22386 : TypedTerm cData17147 cData4 :=
  (.neg cData22385)

def cData22387 : TypedTerm cData17147 cData4 :=
  (.add cData22384 cData22386)

def cData22388 : TypedTerm cData17147 cData4 :=
  (.mul cData22387 cData22284)

def cData22389 : TypedTerm cData17147 cData4 :=
  (.add cData22374 cData22375)

def cData22390 : TypedTerm cData17147 cData4 :=
  (.mul cData22389 cData22289)

def cData22391 : TypedTerm cData17147 cData4 :=
  (.add cData22388 cData22390)

def cData22392 : TypedTerm cData17147 cData5 :=
  (.pair cData22383 cData22391)

def cData22393 : TypedFormula cData17147 :=
  (.eq cData22364 cData22392)

def cData22394 : TypedTerm cData22142 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData22395 : TypedTerm cData22142 cData11 :=
  (.snd cData22394)

def cData22396 : TypedTerm cData22142 cData10 :=
  (.snd cData22395)

def cData22397 : TypedTerm cData22142 cData9 :=
  (.snd cData22396)

def cData22398 : TypedTerm cData22142 cData6 :=
  (.app cData22397 cData22147)

def cData22399 : TypedTerm cData22151 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData22400 : TypedTerm cData22151 cData4 :=
  (.ite cData22399 cData22169 cData22174)

def cData22401 : TypedTerm cData22151 cData4 :=
  (.mul cData22153 cData22400)

def cData22402 : TypedTerm cData22149 cData4 :=
  (.sum cData22150 cData22401)

def cData22403 : TypedTerm cData22142 cData6 :=
  (.lam cData22402)

def cData22404 : TypedFormula cData22142 :=
  (.eq cData22398 cData22403)

def cData22405 : TypedTerm cData22142 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData22406 : TypedTerm cData22142 cData12 :=
  (.snd cData22405)

def cData22407 : TypedTerm cData22142 cData11 :=
  (.snd cData22406)

def cData22408 : TypedTerm cData22142 cData10 :=
  (.snd cData22407)

def cData22409 : TypedTerm cData22142 cData9 :=
  (.snd cData22408)

def cData22410 : TypedTerm cData22142 cData6 :=
  (.app cData22409 cData22147)

def cData22411 : TypedTerm cData22151 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData22412 : TypedTerm cData22151 cData11 :=
  (.snd cData22411)

def cData22413 : TypedTerm cData22151 cData10 :=
  (.snd cData22412)

def cData22414 : TypedTerm cData22151 cData5 :=
  (.fst cData22413)

def cData22415 : TypedTerm cData22151 cData4 :=
  (.fst cData22414)

def cData22416 : TypedTerm cData22151 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData22417 : TypedTerm cData22151 cData4 :=
  (.fst cData22416)

def cData22418 : TypedTerm cData22151 cData4 :=
  (.star cData22417)

def cData22419 : TypedTerm cData22151 cData4 :=
  (.mul cData22415 cData22418)

def cData22420 : TypedTerm cData22151 cData4 :=
  (.star cData22415)

def cData22421 : TypedTerm cData22151 cData4 :=
  (.mul cData22417 cData22420)

def cData22422 : TypedTerm cData22151 cData4 :=
  (.neg cData22421)

def cData22423 : TypedTerm cData22151 cData4 :=
  (.add cData22419 cData22422)

def cData22424 : TypedTerm cData22151 cData4 :=
  (.snd cData22414)

def cData22425 : TypedTerm cData22151 cData4 :=
  (.snd cData22416)

def cData22426 : TypedTerm cData22151 cData4 :=
  (.star cData22425)

def cData22427 : TypedTerm cData22151 cData4 :=
  (.mul cData22424 cData22426)

def cData22428 : TypedTerm cData22151 cData4 :=
  (.star cData22424)

def cData22429 : TypedTerm cData22151 cData4 :=
  (.mul cData22425 cData22428)

def cData22430 : TypedTerm cData22151 cData4 :=
  (.neg cData22429)

def cData22431 : TypedTerm cData22151 cData4 :=
  (.add cData22427 cData22430)

def cData22432 : TypedTerm cData22151 cData4 :=
  (.add cData22423 cData22431)

def cData22433 : TypedTerm cData22151 cData4 :=
  (.add cData22423 cData22432)

def cData22434 : TypedTerm cData22151 cData4 :=
  (.mul cData22433 cData22159)

def cData22435 : TypedTerm cData22151 cData4 :=
  (.mul cData22415 cData22426)

def cData22436 : TypedTerm cData22151 cData4 :=
  (.mul cData22417 cData22428)

def cData22437 : TypedTerm cData22151 cData4 :=
  (.neg cData22436)

def cData22438 : TypedTerm cData22151 cData4 :=
  (.add cData22435 cData22437)

def cData22439 : TypedTerm cData22151 cData4 :=
  (.mul cData22438 cData22163)

def cData22440 : TypedTerm cData22151 cData4 :=
  (.add cData22434 cData22439)

def cData22441 : TypedTerm cData22151 cData4 :=
  (.mul cData22424 cData22418)

def cData22442 : TypedTerm cData22151 cData4 :=
  (.mul cData22425 cData22420)

def cData22443 : TypedTerm cData22151 cData4 :=
  (.neg cData22442)

def cData22444 : TypedTerm cData22151 cData4 :=
  (.add cData22441 cData22443)

def cData22445 : TypedTerm cData22151 cData4 :=
  (.mul cData22444 cData22159)

def cData22446 : TypedTerm cData22151 cData4 :=
  (.add cData22431 cData22432)

def cData22447 : TypedTerm cData22151 cData4 :=
  (.mul cData22446 cData22163)

def cData22448 : TypedTerm cData22151 cData4 :=
  (.add cData22445 cData22447)

def cData22449 : TypedTerm cData22151 cData5 :=
  (.pair cData22440 cData22448)

def cData22450 : TypedTerm cData22151 cData4 :=
  (.fst cData22449)

def cData22451 : TypedTerm cData22151 cData4 :=
  (.star cData22450)

def cData22452 : TypedTerm cData22151 cData4 :=
  (.mul cData22157 cData22451)

def cData22453 : TypedTerm cData22151 cData4 :=
  (.snd cData22449)

def cData22454 : TypedTerm cData22151 cData4 :=
  (.star cData22453)

def cData22455 : TypedTerm cData22151 cData4 :=
  (.mul cData22162 cData22454)

def cData22456 : TypedTerm cData22151 cData4 :=
  (.add cData22452 cData22455)

def cData22457 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22456)

def cData22458 : TypedTerm cData22151 cData4 :=
  (.mul cData22457 cData22457)

def cData22459 : TypedTerm cData22151 cData4 :=
  (.mul cData22458 cData22457)

def cData22460 : TypedTerm cData22151 cData4 :=
  (.neg cData22456)

def cData22461 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22460)

def cData22462 : TypedTerm cData22151 cData4 :=
  (.mul cData22461 cData22461)

def cData22463 : TypedTerm cData22151 cData4 :=
  (.mul cData22462 cData22461)

def cData22464 : TypedTerm cData22151 cData4 :=
  (.inv cData22463)

def cData22465 : TypedTerm cData22151 cData4 :=
  (.ite cData22399 cData22459 cData22464)

def cData22466 : TypedTerm cData22151 cData4 :=
  (.mul cData22153 cData22465)

def cData22467 : TypedTerm cData22149 cData4 :=
  (.sum cData22150 cData22466)

def cData22468 : TypedTerm cData22142 cData6 :=
  (.lam cData22467)

def cData22469 : TypedFormula cData22142 :=
  (.eq cData22410 cData22468)

def cData22470 : TypedFormula cData22142 :=
  (.imp cData22404 cData22469)

def cData22471 : TypedFormula cData22141 :=
  (.all cData16 cData22470)

def cData22472 : TypedFormula cData17147 :=
  (.all cData8 cData22471)

def cData22473 : TypedFormula cData17147 :=
  (.conj cData22393 cData22472)

def cData22474 : TypedFormula cData17147 :=
  (.conj cData22362 cData22473)

def cData22475 : TypedFormula cData17147 :=
  (.conj cData22359 cData22474)

def cData22476 : TypedFormula cData17147 :=
  (.conj cData22356 cData22475)

def cData22477 : TypedFormula cData17147 :=
  (.conj cData22302 cData22476)

def cData22478 : TypedTerm cData17147 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData22479 : TypedTerm cData17147 cData4 :=
  (.fst cData22478)

def cData22480 : TypedTerm cData17147 cData4 :=
  (.mul cData22285 cData22479)

def cData22481 : TypedTerm cData17147 cData4 :=
  (.snd cData22478)

def cData22482 : TypedTerm cData17147 cData4 :=
  (.mul cData22290 cData22481)

def cData22483 : TypedTerm cData17147 cData4 :=
  (.add cData22480 cData22482)

def cData22484 : TypedFormula cData17147 :=
  (.eq cData22483 cData22294)

def cData22485 : TypedTerm cData17147 cData4 :=
  (.mul cData22284 cData22481)

def cData22486 : TypedTerm cData17147 cData4 :=
  (.mul cData22289 cData22479)

def cData22487 : TypedTerm cData17147 cData4 :=
  (.neg cData22486)

def cData22488 : TypedTerm cData17147 cData4 :=
  (.add cData22485 cData22487)

def cData22489 : TypedFormula cData17147 :=
  (.eq cData22488 cData22300)

def cData22490 : TypedFormula cData17147 :=
  (.conj cData22484 cData22489)

def cData22491 : TypedTerm cData17147 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData22492 : TypedTerm cData17147 cData7 :=
  (.fst cData22491)

def cData22493 : TypedTerm cData22033 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData22494 : TypedTerm cData22033 cData4 :=
  (.fst cData22493)

def cData22495 : TypedTerm cData22033 cData4 :=
  (.star cData22494)

def cData22496 : TypedTerm cData22033 cData4 :=
  (.mul cData22310 cData22495)

def cData22497 : TypedTerm cData22033 cData4 :=
  (.mul cData22494 cData22315)

def cData22498 : TypedTerm cData22033 cData4 :=
  (.neg cData22497)

def cData22499 : TypedTerm cData22033 cData4 :=
  (.add cData22496 cData22498)

def cData22500 : TypedTerm cData22033 cData4 :=
  (.snd cData22493)

def cData22501 : TypedTerm cData22033 cData4 :=
  (.star cData22500)

def cData22502 : TypedTerm cData22033 cData4 :=
  (.mul cData22319 cData22501)

def cData22503 : TypedTerm cData22033 cData4 :=
  (.mul cData22500 cData22323)

def cData22504 : TypedTerm cData22033 cData4 :=
  (.neg cData22503)

def cData22505 : TypedTerm cData22033 cData4 :=
  (.add cData22502 cData22504)

def cData22506 : TypedTerm cData22033 cData4 :=
  (.add cData22499 cData22505)

def cData22507 : TypedTerm cData22033 cData4 :=
  (.add cData22499 cData22506)

def cData22508 : TypedTerm cData22033 cData4 :=
  (.mul cData22507 cData22059)

def cData22509 : TypedTerm cData22033 cData4 :=
  (.mul cData22310 cData22501)

def cData22510 : TypedTerm cData22033 cData4 :=
  (.mul cData22494 cData22323)

def cData22511 : TypedTerm cData22033 cData4 :=
  (.neg cData22510)

def cData22512 : TypedTerm cData22033 cData4 :=
  (.add cData22509 cData22511)

def cData22513 : TypedTerm cData22033 cData4 :=
  (.mul cData22512 cData22065)

def cData22514 : TypedTerm cData22033 cData4 :=
  (.add cData22508 cData22513)

def cData22515 : TypedTerm cData22033 cData4 :=
  (.mul cData22319 cData22495)

def cData22516 : TypedTerm cData22033 cData4 :=
  (.mul cData22500 cData22315)

def cData22517 : TypedTerm cData22033 cData4 :=
  (.neg cData22516)

def cData22518 : TypedTerm cData22033 cData4 :=
  (.add cData22515 cData22517)

def cData22519 : TypedTerm cData22033 cData4 :=
  (.mul cData22518 cData22059)

def cData22520 : TypedTerm cData22033 cData4 :=
  (.add cData22505 cData22506)

def cData22521 : TypedTerm cData22033 cData4 :=
  (.mul cData22520 cData22065)

def cData22522 : TypedTerm cData22033 cData4 :=
  (.add cData22519 cData22521)

def cData22523 : TypedTerm cData22033 cData5 :=
  (.pair cData22514 cData22522)

def cData22524 : TypedTerm cData22033 cData6 :=
  (.app cData22306 cData22523)

def cData22525 : TypedTerm cData22033 cData4 :=
  (.mul cData22507 cData22079)

def cData22526 : TypedTerm cData22033 cData4 :=
  (.mul cData22512 cData22081)

def cData22527 : TypedTerm cData22033 cData4 :=
  (.add cData22525 cData22526)

def cData22528 : TypedTerm cData22033 cData4 :=
  (.mul cData22518 cData22079)

def cData22529 : TypedTerm cData22033 cData4 :=
  (.mul cData22520 cData22081)

def cData22530 : TypedTerm cData22033 cData4 :=
  (.add cData22528 cData22529)

def cData22531 : TypedTerm cData22033 cData5 :=
  (.pair cData22527 cData22530)

def cData22532 : TypedTerm cData22033 cData4 :=
  (.app cData22524 cData22531)

def cData22533 : TypedTerm cData22032 cData6 :=
  (.lam cData22532)

def cData22534 : TypedTerm cData17147 cData7 :=
  (.lam cData22533)

def cData22535 : TypedFormula cData17147 :=
  (.eq cData22492 cData22534)

def cData22536 : TypedTerm cData17147 cData12 :=
  (.snd cData22491)

def cData22537 : TypedTerm cData17147 cData7 :=
  (.fst cData22536)

def cData22538 : TypedFormula cData17147 :=
  (.eq cData22537 cData22492)

def cData22539 : TypedTerm cData17147 cData11 :=
  (.snd cData22536)

def cData22540 : TypedTerm cData17147 cData4 :=
  (.fst cData22539)

def cData22541 : TypedFormula cData17147 :=
  (.eq cData22540 cData22300)

def cData22542 : TypedTerm cData17147 cData10 :=
  (.snd cData22539)

def cData22543 : TypedTerm cData17147 cData5 :=
  (.fst cData22542)

def cData22544 : TypedTerm cData17147 cData4 :=
  (.star cData22479)

def cData22545 : TypedTerm cData17147 cData4 :=
  (.mul cData22284 cData22544)

def cData22546 : TypedTerm cData17147 cData4 :=
  (.mul cData22479 cData22285)

def cData22547 : TypedTerm cData17147 cData4 :=
  (.neg cData22546)

def cData22548 : TypedTerm cData17147 cData4 :=
  (.add cData22545 cData22547)

def cData22549 : TypedTerm cData17147 cData4 :=
  (.star cData22481)

def cData22550 : TypedTerm cData17147 cData4 :=
  (.mul cData22289 cData22549)

def cData22551 : TypedTerm cData17147 cData4 :=
  (.mul cData22481 cData22290)

def cData22552 : TypedTerm cData17147 cData4 :=
  (.neg cData22551)

def cData22553 : TypedTerm cData17147 cData4 :=
  (.add cData22550 cData22552)

def cData22554 : TypedTerm cData17147 cData4 :=
  (.add cData22548 cData22553)

def cData22555 : TypedTerm cData17147 cData4 :=
  (.add cData22548 cData22554)

def cData22556 : TypedTerm cData17147 cData4 :=
  (.mul cData22555 cData22284)

def cData22557 : TypedTerm cData17147 cData4 :=
  (.mul cData22284 cData22549)

def cData22558 : TypedTerm cData17147 cData4 :=
  (.mul cData22479 cData22290)

def cData22559 : TypedTerm cData17147 cData4 :=
  (.neg cData22558)

def cData22560 : TypedTerm cData17147 cData4 :=
  (.add cData22557 cData22559)

def cData22561 : TypedTerm cData17147 cData4 :=
  (.mul cData22560 cData22289)

def cData22562 : TypedTerm cData17147 cData4 :=
  (.add cData22556 cData22561)

def cData22563 : TypedTerm cData17147 cData4 :=
  (.mul cData22289 cData22544)

def cData22564 : TypedTerm cData17147 cData4 :=
  (.mul cData22481 cData22285)

def cData22565 : TypedTerm cData17147 cData4 :=
  (.neg cData22564)

def cData22566 : TypedTerm cData17147 cData4 :=
  (.add cData22563 cData22565)

def cData22567 : TypedTerm cData17147 cData4 :=
  (.mul cData22566 cData22284)

def cData22568 : TypedTerm cData17147 cData4 :=
  (.add cData22553 cData22554)

def cData22569 : TypedTerm cData17147 cData4 :=
  (.mul cData22568 cData22289)

def cData22570 : TypedTerm cData17147 cData4 :=
  (.add cData22567 cData22569)

def cData22571 : TypedTerm cData17147 cData5 :=
  (.pair cData22562 cData22570)

def cData22572 : TypedFormula cData17147 :=
  (.eq cData22543 cData22571)

def cData22573 : TypedTerm cData22142 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData22574 : TypedTerm cData22142 cData12 :=
  (.snd cData22573)

def cData22575 : TypedTerm cData22142 cData11 :=
  (.snd cData22574)

def cData22576 : TypedTerm cData22142 cData10 :=
  (.snd cData22575)

def cData22577 : TypedTerm cData22142 cData9 :=
  (.snd cData22576)

def cData22578 : TypedTerm cData22142 cData6 :=
  (.app cData22577 cData22147)

def cData22579 : TypedTerm cData22151 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData22580 : TypedTerm cData22151 cData4 :=
  (.fst cData22579)

def cData22581 : TypedTerm cData22151 cData4 :=
  (.star cData22580)

def cData22582 : TypedTerm cData22151 cData4 :=
  (.mul cData22415 cData22581)

def cData22583 : TypedTerm cData22151 cData4 :=
  (.mul cData22580 cData22420)

def cData22584 : TypedTerm cData22151 cData4 :=
  (.neg cData22583)

def cData22585 : TypedTerm cData22151 cData4 :=
  (.add cData22582 cData22584)

def cData22586 : TypedTerm cData22151 cData4 :=
  (.snd cData22579)

def cData22587 : TypedTerm cData22151 cData4 :=
  (.star cData22586)

def cData22588 : TypedTerm cData22151 cData4 :=
  (.mul cData22424 cData22587)

def cData22589 : TypedTerm cData22151 cData4 :=
  (.mul cData22586 cData22428)

def cData22590 : TypedTerm cData22151 cData4 :=
  (.neg cData22589)

def cData22591 : TypedTerm cData22151 cData4 :=
  (.add cData22588 cData22590)

def cData22592 : TypedTerm cData22151 cData4 :=
  (.add cData22585 cData22591)

def cData22593 : TypedTerm cData22151 cData4 :=
  (.add cData22585 cData22592)

def cData22594 : TypedTerm cData22151 cData4 :=
  (.mul cData22593 cData22159)

def cData22595 : TypedTerm cData22151 cData4 :=
  (.mul cData22415 cData22587)

def cData22596 : TypedTerm cData22151 cData4 :=
  (.mul cData22580 cData22428)

def cData22597 : TypedTerm cData22151 cData4 :=
  (.neg cData22596)

def cData22598 : TypedTerm cData22151 cData4 :=
  (.add cData22595 cData22597)

def cData22599 : TypedTerm cData22151 cData4 :=
  (.mul cData22598 cData22163)

def cData22600 : TypedTerm cData22151 cData4 :=
  (.add cData22594 cData22599)

def cData22601 : TypedTerm cData22151 cData4 :=
  (.mul cData22424 cData22581)

def cData22602 : TypedTerm cData22151 cData4 :=
  (.mul cData22586 cData22420)

def cData22603 : TypedTerm cData22151 cData4 :=
  (.neg cData22602)

def cData22604 : TypedTerm cData22151 cData4 :=
  (.add cData22601 cData22603)

def cData22605 : TypedTerm cData22151 cData4 :=
  (.mul cData22604 cData22159)

def cData22606 : TypedTerm cData22151 cData4 :=
  (.add cData22591 cData22592)

def cData22607 : TypedTerm cData22151 cData4 :=
  (.mul cData22606 cData22163)

def cData22608 : TypedTerm cData22151 cData4 :=
  (.add cData22605 cData22607)

def cData22609 : TypedTerm cData22151 cData5 :=
  (.pair cData22600 cData22608)

def cData22610 : TypedTerm cData22151 cData4 :=
  (.fst cData22609)

def cData22611 : TypedTerm cData22151 cData4 :=
  (.star cData22610)

def cData22612 : TypedTerm cData22151 cData4 :=
  (.mul cData22157 cData22611)

def cData22613 : TypedTerm cData22151 cData4 :=
  (.snd cData22609)

def cData22614 : TypedTerm cData22151 cData4 :=
  (.star cData22613)

def cData22615 : TypedTerm cData22151 cData4 :=
  (.mul cData22162 cData22614)

def cData22616 : TypedTerm cData22151 cData4 :=
  (.add cData22612 cData22615)

def cData22617 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22616)

def cData22618 : TypedTerm cData22151 cData4 :=
  (.mul cData22617 cData22617)

def cData22619 : TypedTerm cData22151 cData4 :=
  (.mul cData22618 cData22617)

def cData22620 : TypedTerm cData22151 cData4 :=
  (.neg cData22616)

def cData22621 : TypedTerm cData22151 cData4 :=
  (.add cData22155 cData22620)

def cData22622 : TypedTerm cData22151 cData4 :=
  (.mul cData22621 cData22621)

def cData22623 : TypedTerm cData22151 cData4 :=
  (.mul cData22622 cData22621)

def cData22624 : TypedTerm cData22151 cData4 :=
  (.inv cData22623)

def cData22625 : TypedTerm cData22151 cData4 :=
  (.ite cData22399 cData22619 cData22624)

def cData22626 : TypedTerm cData22151 cData4 :=
  (.mul cData22153 cData22625)

def cData22627 : TypedTerm cData22149 cData4 :=
  (.sum cData22150 cData22626)

def cData22628 : TypedTerm cData22142 cData6 :=
  (.lam cData22627)

def cData22629 : TypedFormula cData22142 :=
  (.eq cData22578 cData22628)

def cData22630 : TypedFormula cData22142 :=
  (.imp cData22404 cData22629)

def cData22631 : TypedFormula cData22141 :=
  (.all cData16 cData22630)

def cData22632 : TypedFormula cData17147 :=
  (.all cData8 cData22631)

def cData22633 : TypedFormula cData17147 :=
  (.conj cData22572 cData22632)

def cData22634 : TypedFormula cData17147 :=
  (.conj cData22541 cData22633)

def cData22635 : TypedFormula cData17147 :=
  (.conj cData22538 cData22634)

def cData22636 : TypedFormula cData17147 :=
  (.conj cData22535 cData22635)

def cData22637 : TypedFormula cData17147 :=
  (.conj cData22490 cData22636)

def cData22638 : TypedFormula cData22142 :=
  (.eq cData22410 cData22403)

def cData22639 : TypedFormula cData22141 :=
  (.ex cData16 cData22638)

def cData22640 : TypedFormula cData17147 :=
  (.all cData8 cData22639)

def cData22641 : TypedTerm cData17147 cData7 :=
  (.fst cData22280)

def cData22642 : TypedTerm cData22033 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData22643 : TypedTerm cData22033 cData4 :=
  .one

def cData22644 : TypedTerm cData22033 cData4 :=
  (.star cData22079)

def cData22645 : TypedTerm cData22033 cData4 :=
  (.mul cData22059 cData22644)

def cData22646 : TypedTerm cData22033 cData4 :=
  (.star cData22081)

def cData22647 : TypedTerm cData22033 cData4 :=
  (.mul cData22065 cData22646)

def cData22648 : TypedTerm cData22033 cData4 :=
  (.add cData22645 cData22647)

def cData22649 : TypedTerm cData22033 cData4 :=
  (.add cData22643 cData22648)

def cData22650 : TypedTerm cData22033 cData4 :=
  (.mul cData22649 cData22649)

def cData22651 : TypedTerm cData22033 cData4 :=
  (.mul cData22650 cData22649)

def cData22652 : TypedTerm cData22033 cData4 :=
  (.neg cData22648)

def cData22653 : TypedTerm cData22033 cData4 :=
  (.add cData22643 cData22652)

def cData22654 : TypedTerm cData22033 cData4 :=
  (.mul cData22653 cData22653)

def cData22655 : TypedTerm cData22033 cData4 :=
  (.mul cData22654 cData22653)

def cData22656 : TypedTerm cData22033 cData4 :=
  (.inv cData22655)

def cData22657 : TypedTerm cData22033 cData4 :=
  (.ite cData22642 cData22651 cData22656)

def cData22658 : TypedTerm cData22032 cData6 :=
  (.lam cData22657)

def cData22659 : TypedTerm cData17147 cData7 :=
  (.lam cData22658)

def cData22660 : TypedFormula cData17147 :=
  (.eq cData22641 cData22659)

def cData22661 : TypedTerm cData17147 cData4 :=
  (.star cData22300)

def cData22662 : TypedTerm cData17147 cData4 :=
  (.mul cData22661 cData22300)

def cData22663 : TypedTerm cData17147 cData4 :=
  .one

def cData22664 : TypedFormula cData17147 :=
  (.eq cData22662 cData22663)

def cData22665 : TypedTerm cData17147 cData4 :=
  (.mul cData22285 cData22284)

def cData22666 : TypedTerm cData17147 cData4 :=
  (.mul cData22290 cData22289)

def cData22667 : TypedTerm cData17147 cData4 :=
  (.add cData22665 cData22666)

def cData22668 : TypedFormula cData17147 :=
  (.eq cData22667 cData22663)

def cData22669 : TypedFormula cData17147 :=
  (.conj cData22664 cData22668)

def cData22670 : TypedFormula cData17147 :=
  (.conj cData22660 cData22669)

def cData22671 : TypedTerm cData22032 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData22672 : TypedTerm cData22032 cData11 :=
  (.snd cData22671)

def cData22673 : TypedTerm cData22032 cData10 :=
  (.snd cData22672)

def cData22674 : TypedTerm cData22032 cData5 :=
  (.fst cData22673)

def cData22675 : TypedTerm cData22032 cData4 :=
  (.fst cData22674)

def cData22676 : TypedTerm cData22032 cData4 :=
  (.star cData22675)

def cData22677 : TypedTerm cData22032 cData5 :=
  (.bound .zero)

def cData22678 : TypedTerm cData22032 cData4 :=
  (.fst cData22677)

def cData22679 : TypedTerm cData22032 cData4 :=
  (.mul cData22676 cData22678)

def cData22680 : TypedTerm cData22032 cData4 :=
  (.snd cData22674)

def cData22681 : TypedTerm cData22032 cData4 :=
  (.star cData22680)

def cData22682 : TypedTerm cData22032 cData4 :=
  (.snd cData22677)

def cData22683 : TypedTerm cData22032 cData4 :=
  (.mul cData22681 cData22682)

def cData22684 : TypedTerm cData22032 cData4 :=
  (.add cData22679 cData22683)

def cData22685 : TypedTerm cData22032 cData4 :=
  .zero

def cData22686 : TypedFormula cData22032 :=
  (.eq cData22684 cData22685)

def cData22687 : TypedTerm cData22032 cData4 :=
  (.mul cData22675 cData22682)

def cData22688 : TypedTerm cData22032 cData4 :=
  (.mul cData22680 cData22678)

def cData22689 : TypedTerm cData22032 cData4 :=
  (.neg cData22688)

def cData22690 : TypedTerm cData22032 cData4 :=
  (.add cData22687 cData22689)

def cData22691 : TypedTerm cData22032 cData4 :=
  (.fst cData22672)

def cData22692 : TypedFormula cData22032 :=
  (.eq cData22690 cData22691)

def cData22693 : TypedFormula cData22032 :=
  (.conj cData22686 cData22692)

def cData22694 : TypedTerm cData22032 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData22695 : TypedTerm cData22032 cData7 :=
  (.fst cData22694)

def cData22696 : List Ty :=
  [cData5, cData5, cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22697 : TypedTerm cData22696 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData22698 : TypedTerm cData22696 cData7 :=
  (.fst cData22697)

def cData22699 : TypedTerm cData22696 cData11 :=
  (.snd cData22697)

def cData22700 : TypedTerm cData22696 cData10 :=
  (.snd cData22699)

def cData22701 : TypedTerm cData22696 cData5 :=
  (.fst cData22700)

def cData22702 : TypedTerm cData22696 cData4 :=
  (.fst cData22701)

def cData22703 : TypedTerm cData22696 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData22704 : TypedTerm cData22696 cData4 :=
  (.fst cData22703)

def cData22705 : TypedTerm cData22696 cData4 :=
  (.star cData22704)

def cData22706 : TypedTerm cData22696 cData4 :=
  (.mul cData22702 cData22705)

def cData22707 : TypedTerm cData22696 cData4 :=
  (.star cData22702)

def cData22708 : TypedTerm cData22696 cData4 :=
  (.mul cData22704 cData22707)

def cData22709 : TypedTerm cData22696 cData4 :=
  (.neg cData22708)

def cData22710 : TypedTerm cData22696 cData4 :=
  (.add cData22706 cData22709)

def cData22711 : TypedTerm cData22696 cData4 :=
  (.snd cData22701)

def cData22712 : TypedTerm cData22696 cData4 :=
  (.snd cData22703)

def cData22713 : TypedTerm cData22696 cData4 :=
  (.star cData22712)

def cData22714 : TypedTerm cData22696 cData4 :=
  (.mul cData22711 cData22713)

def cData22715 : TypedTerm cData22696 cData4 :=
  (.star cData22711)

def cData22716 : TypedTerm cData22696 cData4 :=
  (.mul cData22712 cData22715)

def cData22717 : TypedTerm cData22696 cData4 :=
  (.neg cData22716)

def cData22718 : TypedTerm cData22696 cData4 :=
  (.add cData22714 cData22717)

def cData22719 : TypedTerm cData22696 cData4 :=
  (.add cData22710 cData22718)

def cData22720 : TypedTerm cData22696 cData4 :=
  (.add cData22710 cData22719)

def cData22721 : TypedTerm cData22696 cData5 :=
  (.bound (.succ .zero))

def cData22722 : TypedTerm cData22696 cData4 :=
  (.fst cData22721)

def cData22723 : TypedTerm cData22696 cData4 :=
  (.mul cData22720 cData22722)

def cData22724 : TypedTerm cData22696 cData4 :=
  (.mul cData22702 cData22713)

def cData22725 : TypedTerm cData22696 cData4 :=
  (.mul cData22704 cData22715)

def cData22726 : TypedTerm cData22696 cData4 :=
  (.neg cData22725)

def cData22727 : TypedTerm cData22696 cData4 :=
  (.add cData22724 cData22726)

def cData22728 : TypedTerm cData22696 cData4 :=
  (.snd cData22721)

def cData22729 : TypedTerm cData22696 cData4 :=
  (.mul cData22727 cData22728)

def cData22730 : TypedTerm cData22696 cData4 :=
  (.add cData22723 cData22729)

def cData22731 : TypedTerm cData22696 cData4 :=
  (.mul cData22711 cData22705)

def cData22732 : TypedTerm cData22696 cData4 :=
  (.mul cData22712 cData22707)

def cData22733 : TypedTerm cData22696 cData4 :=
  (.neg cData22732)

def cData22734 : TypedTerm cData22696 cData4 :=
  (.add cData22731 cData22733)

def cData22735 : TypedTerm cData22696 cData4 :=
  (.mul cData22734 cData22722)

def cData22736 : TypedTerm cData22696 cData4 :=
  (.add cData22718 cData22719)

def cData22737 : TypedTerm cData22696 cData4 :=
  (.mul cData22736 cData22728)

def cData22738 : TypedTerm cData22696 cData4 :=
  (.add cData22735 cData22737)

def cData22739 : TypedTerm cData22696 cData5 :=
  (.pair cData22730 cData22738)

def cData22740 : TypedTerm cData22696 cData6 :=
  (.app cData22698 cData22739)

def cData22741 : TypedTerm cData22696 cData5 :=
  (.bound .zero)

def cData22742 : TypedTerm cData22696 cData4 :=
  (.fst cData22741)

def cData22743 : TypedTerm cData22696 cData4 :=
  (.mul cData22720 cData22742)

def cData22744 : TypedTerm cData22696 cData4 :=
  (.snd cData22741)

def cData22745 : TypedTerm cData22696 cData4 :=
  (.mul cData22727 cData22744)

def cData22746 : TypedTerm cData22696 cData4 :=
  (.add cData22743 cData22745)

def cData22747 : TypedTerm cData22696 cData4 :=
  (.mul cData22734 cData22742)

def cData22748 : TypedTerm cData22696 cData4 :=
  (.mul cData22736 cData22744)

def cData22749 : TypedTerm cData22696 cData4 :=
  (.add cData22747 cData22748)

def cData22750 : TypedTerm cData22696 cData5 :=
  (.pair cData22746 cData22749)

def cData22751 : TypedTerm cData22696 cData4 :=
  (.app cData22740 cData22750)

def cData22752 : TypedTerm cData22033 cData6 :=
  (.lam cData22751)

def cData22753 : TypedTerm cData22032 cData7 :=
  (.lam cData22752)

def cData22754 : TypedFormula cData22032 :=
  (.eq cData22695 cData22753)

def cData22755 : TypedTerm cData22032 cData12 :=
  (.snd cData22694)

def cData22756 : TypedTerm cData22032 cData7 :=
  (.fst cData22755)

def cData22757 : TypedFormula cData22032 :=
  (.eq cData22756 cData22695)

def cData22758 : TypedTerm cData22032 cData11 :=
  (.snd cData22755)

def cData22759 : TypedTerm cData22032 cData4 :=
  (.fst cData22758)

def cData22760 : TypedFormula cData22032 :=
  (.eq cData22759 cData22691)

def cData22761 : TypedTerm cData22032 cData10 :=
  (.snd cData22758)

def cData22762 : TypedTerm cData22032 cData5 :=
  (.fst cData22761)

def cData22763 : TypedTerm cData22032 cData4 :=
  (.star cData22678)

def cData22764 : TypedTerm cData22032 cData4 :=
  (.mul cData22675 cData22763)

def cData22765 : TypedTerm cData22032 cData4 :=
  (.mul cData22678 cData22676)

def cData22766 : TypedTerm cData22032 cData4 :=
  (.neg cData22765)

def cData22767 : TypedTerm cData22032 cData4 :=
  (.add cData22764 cData22766)

def cData22768 : TypedTerm cData22032 cData4 :=
  (.star cData22682)

def cData22769 : TypedTerm cData22032 cData4 :=
  (.mul cData22680 cData22768)

def cData22770 : TypedTerm cData22032 cData4 :=
  (.mul cData22682 cData22681)

def cData22771 : TypedTerm cData22032 cData4 :=
  (.neg cData22770)

def cData22772 : TypedTerm cData22032 cData4 :=
  (.add cData22769 cData22771)

def cData22773 : TypedTerm cData22032 cData4 :=
  (.add cData22767 cData22772)

def cData22774 : TypedTerm cData22032 cData4 :=
  (.add cData22767 cData22773)

def cData22775 : TypedTerm cData22032 cData4 :=
  (.mul cData22774 cData22675)

def cData22776 : TypedTerm cData22032 cData4 :=
  (.mul cData22675 cData22768)

def cData22777 : TypedTerm cData22032 cData4 :=
  (.mul cData22678 cData22681)

def cData22778 : TypedTerm cData22032 cData4 :=
  (.neg cData22777)

def cData22779 : TypedTerm cData22032 cData4 :=
  (.add cData22776 cData22778)

def cData22780 : TypedTerm cData22032 cData4 :=
  (.mul cData22779 cData22680)

def cData22781 : TypedTerm cData22032 cData4 :=
  (.add cData22775 cData22780)

def cData22782 : TypedTerm cData22032 cData4 :=
  (.mul cData22680 cData22763)

def cData22783 : TypedTerm cData22032 cData4 :=
  (.mul cData22682 cData22676)

def cData22784 : TypedTerm cData22032 cData4 :=
  (.neg cData22783)

def cData22785 : TypedTerm cData22032 cData4 :=
  (.add cData22782 cData22784)

def cData22786 : TypedTerm cData22032 cData4 :=
  (.mul cData22785 cData22675)

def cData22787 : TypedTerm cData22032 cData4 :=
  (.add cData22772 cData22773)

def cData22788 : TypedTerm cData22032 cData4 :=
  (.mul cData22787 cData22680)

def cData22789 : TypedTerm cData22032 cData4 :=
  (.add cData22786 cData22788)

def cData22790 : TypedTerm cData22032 cData5 :=
  (.pair cData22781 cData22789)

def cData22791 : TypedFormula cData22032 :=
  (.eq cData22762 cData22790)

def cData22792 : List Ty :=
  [cData8, cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22793 : List Ty :=
  [cData16, cData8, cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22794 : TypedTerm cData22793 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData22795 : TypedTerm cData22793 cData11 :=
  (.snd cData22794)

def cData22796 : TypedTerm cData22793 cData10 :=
  (.snd cData22795)

def cData22797 : TypedTerm cData22793 cData9 :=
  (.snd cData22796)

def cData22798 : TypedTerm cData22793 cData8 :=
  (.bound (.succ .zero))

def cData22799 : TypedTerm cData22793 cData6 :=
  (.app cData22797 cData22798)

def cData22800 : List Ty :=
  [cData5, cData16, cData8, cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22801 : TypedTerm cData22800 cData16 :=
  (.bound (.succ .zero))

def cData22802 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData22803 : TypedTerm cData22802 cData15 :=
  (.bound .zero)

def cData22804 : TypedTerm cData22802 cData4 :=
  (.fst cData22803)

def cData22805 : TypedTerm cData22802 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData22806 : TypedTerm cData22802 cData4 :=
  .one

def cData22807 : TypedTerm cData22802 cData5 :=
  (.bound (.succ .zero))

def cData22808 : TypedTerm cData22802 cData4 :=
  (.fst cData22807)

def cData22809 : TypedTerm cData22802 cData5 :=
  (.snd cData22803)

def cData22810 : TypedTerm cData22802 cData4 :=
  (.fst cData22809)

def cData22811 : TypedTerm cData22802 cData4 :=
  (.star cData22810)

def cData22812 : TypedTerm cData22802 cData4 :=
  (.mul cData22808 cData22811)

def cData22813 : TypedTerm cData22802 cData4 :=
  (.snd cData22807)

def cData22814 : TypedTerm cData22802 cData4 :=
  (.snd cData22809)

def cData22815 : TypedTerm cData22802 cData4 :=
  (.star cData22814)

def cData22816 : TypedTerm cData22802 cData4 :=
  (.mul cData22813 cData22815)

def cData22817 : TypedTerm cData22802 cData4 :=
  (.add cData22812 cData22816)

def cData22818 : TypedTerm cData22802 cData4 :=
  (.add cData22806 cData22817)

def cData22819 : TypedTerm cData22802 cData4 :=
  (.mul cData22818 cData22818)

def cData22820 : TypedTerm cData22802 cData4 :=
  (.mul cData22819 cData22818)

def cData22821 : TypedTerm cData22802 cData4 :=
  (.neg cData22817)

def cData22822 : TypedTerm cData22802 cData4 :=
  (.add cData22806 cData22821)

def cData22823 : TypedTerm cData22802 cData4 :=
  (.mul cData22822 cData22822)

def cData22824 : TypedTerm cData22802 cData4 :=
  (.mul cData22823 cData22822)

def cData22825 : TypedTerm cData22802 cData4 :=
  (.inv cData22824)

def cData22826 : TypedTerm cData22802 cData4 :=
  (.ite cData22805 cData22820 cData22825)

def cData22827 : TypedTerm cData22802 cData4 :=
  (.mul cData22804 cData22826)

def cData22828 : TypedTerm cData22800 cData4 :=
  (.sum cData22801 cData22827)

def cData22829 : TypedTerm cData22793 cData6 :=
  (.lam cData22828)

def cData22830 : TypedFormula cData22793 :=
  (.eq cData22799 cData22829)

def cData22831 : TypedTerm cData22793 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData22832 : TypedTerm cData22793 cData12 :=
  (.snd cData22831)

def cData22833 : TypedTerm cData22793 cData11 :=
  (.snd cData22832)

def cData22834 : TypedTerm cData22793 cData10 :=
  (.snd cData22833)

def cData22835 : TypedTerm cData22793 cData9 :=
  (.snd cData22834)

def cData22836 : TypedTerm cData22793 cData6 :=
  (.app cData22835 cData22798)

def cData22837 : TypedTerm cData22802 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData22838 : TypedTerm cData22802 cData11 :=
  (.snd cData22837)

def cData22839 : TypedTerm cData22802 cData10 :=
  (.snd cData22838)

def cData22840 : TypedTerm cData22802 cData5 :=
  (.fst cData22839)

def cData22841 : TypedTerm cData22802 cData4 :=
  (.fst cData22840)

def cData22842 : TypedTerm cData22802 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData22843 : TypedTerm cData22802 cData4 :=
  (.fst cData22842)

def cData22844 : TypedTerm cData22802 cData4 :=
  (.star cData22843)

def cData22845 : TypedTerm cData22802 cData4 :=
  (.mul cData22841 cData22844)

def cData22846 : TypedTerm cData22802 cData4 :=
  (.star cData22841)

def cData22847 : TypedTerm cData22802 cData4 :=
  (.mul cData22843 cData22846)

def cData22848 : TypedTerm cData22802 cData4 :=
  (.neg cData22847)

def cData22849 : TypedTerm cData22802 cData4 :=
  (.add cData22845 cData22848)

def cData22850 : TypedTerm cData22802 cData4 :=
  (.snd cData22840)

def cData22851 : TypedTerm cData22802 cData4 :=
  (.snd cData22842)

def cData22852 : TypedTerm cData22802 cData4 :=
  (.star cData22851)

def cData22853 : TypedTerm cData22802 cData4 :=
  (.mul cData22850 cData22852)

def cData22854 : TypedTerm cData22802 cData4 :=
  (.star cData22850)

def cData22855 : TypedTerm cData22802 cData4 :=
  (.mul cData22851 cData22854)

def cData22856 : TypedTerm cData22802 cData4 :=
  (.neg cData22855)

def cData22857 : TypedTerm cData22802 cData4 :=
  (.add cData22853 cData22856)

def cData22858 : TypedTerm cData22802 cData4 :=
  (.add cData22849 cData22857)

def cData22859 : TypedTerm cData22802 cData4 :=
  (.add cData22849 cData22858)

def cData22860 : TypedTerm cData22802 cData4 :=
  (.mul cData22859 cData22810)

def cData22861 : TypedTerm cData22802 cData4 :=
  (.mul cData22841 cData22852)

def cData22862 : TypedTerm cData22802 cData4 :=
  (.mul cData22843 cData22854)

def cData22863 : TypedTerm cData22802 cData4 :=
  (.neg cData22862)

def cData22864 : TypedTerm cData22802 cData4 :=
  (.add cData22861 cData22863)

def cData22865 : TypedTerm cData22802 cData4 :=
  (.mul cData22864 cData22814)

def cData22866 : TypedTerm cData22802 cData4 :=
  (.add cData22860 cData22865)

def cData22867 : TypedTerm cData22802 cData4 :=
  (.mul cData22850 cData22844)

def cData22868 : TypedTerm cData22802 cData4 :=
  (.mul cData22851 cData22846)

def cData22869 : TypedTerm cData22802 cData4 :=
  (.neg cData22868)

def cData22870 : TypedTerm cData22802 cData4 :=
  (.add cData22867 cData22869)

def cData22871 : TypedTerm cData22802 cData4 :=
  (.mul cData22870 cData22810)

def cData22872 : TypedTerm cData22802 cData4 :=
  (.add cData22857 cData22858)

def cData22873 : TypedTerm cData22802 cData4 :=
  (.mul cData22872 cData22814)

def cData22874 : TypedTerm cData22802 cData4 :=
  (.add cData22871 cData22873)

def cData22875 : TypedTerm cData22802 cData5 :=
  (.pair cData22866 cData22874)

def cData22876 : TypedTerm cData22802 cData4 :=
  (.fst cData22875)

def cData22877 : TypedTerm cData22802 cData4 :=
  (.star cData22876)

def cData22878 : TypedTerm cData22802 cData4 :=
  (.mul cData22808 cData22877)

def cData22879 : TypedTerm cData22802 cData4 :=
  (.snd cData22875)

def cData22880 : TypedTerm cData22802 cData4 :=
  (.star cData22879)

def cData22881 : TypedTerm cData22802 cData4 :=
  (.mul cData22813 cData22880)

def cData22882 : TypedTerm cData22802 cData4 :=
  (.add cData22878 cData22881)

def cData22883 : TypedTerm cData22802 cData4 :=
  (.add cData22806 cData22882)

def cData22884 : TypedTerm cData22802 cData4 :=
  (.mul cData22883 cData22883)

def cData22885 : TypedTerm cData22802 cData4 :=
  (.mul cData22884 cData22883)

def cData22886 : TypedTerm cData22802 cData4 :=
  (.neg cData22882)

def cData22887 : TypedTerm cData22802 cData4 :=
  (.add cData22806 cData22886)

def cData22888 : TypedTerm cData22802 cData4 :=
  (.mul cData22887 cData22887)

def cData22889 : TypedTerm cData22802 cData4 :=
  (.mul cData22888 cData22887)

def cData22890 : TypedTerm cData22802 cData4 :=
  (.inv cData22889)

def cData22891 : TypedTerm cData22802 cData4 :=
  (.ite cData22805 cData22885 cData22890)

def cData22892 : TypedTerm cData22802 cData4 :=
  (.mul cData22804 cData22891)

def cData22893 : TypedTerm cData22800 cData4 :=
  (.sum cData22801 cData22892)

def cData22894 : TypedTerm cData22793 cData6 :=
  (.lam cData22893)

def cData22895 : TypedFormula cData22793 :=
  (.eq cData22836 cData22894)

def cData22896 : TypedFormula cData22793 :=
  (.imp cData22830 cData22895)

def cData22897 : TypedFormula cData22792 :=
  (.all cData16 cData22896)

def cData22898 : TypedFormula cData22032 :=
  (.all cData8 cData22897)

def cData22899 : TypedFormula cData22032 :=
  (.conj cData22791 cData22898)

def cData22900 : TypedFormula cData22032 :=
  (.conj cData22760 cData22899)

def cData22901 : TypedFormula cData22032 :=
  (.conj cData22757 cData22900)

def cData22902 : TypedFormula cData22032 :=
  (.conj cData22754 cData22901)

def cData22903 : TypedFormula cData22032 :=
  (.conj cData22693 cData22902)

def cData22904 : TypedFormula cData17147 :=
  (.ex cData5 cData22903)

def cData22905 : TypedFormula cData17147 :=
  (.conj cData22670 cData22904)

def cData22906 : TypedFormula cData17147 :=
  (.conj cData22640 cData22905)

def cData22907 : TypedFormula cData22142 :=
  (.eq cData22578 cData22403)

def cData22908 : TypedFormula cData22141 :=
  (.ex cData16 cData22907)

def cData22909 : TypedFormula cData17147 :=
  (.all cData8 cData22908)

def cData22910 : TypedTerm cData22032 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData22911 : TypedTerm cData22032 cData7 :=
  (.fst cData22910)

def cData22912 : TypedFormula cData22032 :=
  (.eq cData22911 cData22753)

def cData22913 : TypedTerm cData22032 cData12 :=
  (.snd cData22910)

def cData22914 : TypedTerm cData22032 cData7 :=
  (.fst cData22913)

def cData22915 : TypedFormula cData22032 :=
  (.eq cData22914 cData22911)

def cData22916 : TypedTerm cData22032 cData11 :=
  (.snd cData22913)

def cData22917 : TypedTerm cData22032 cData4 :=
  (.fst cData22916)

def cData22918 : TypedFormula cData22032 :=
  (.eq cData22917 cData22691)

def cData22919 : TypedTerm cData22032 cData10 :=
  (.snd cData22916)

def cData22920 : TypedTerm cData22032 cData5 :=
  (.fst cData22919)

def cData22921 : TypedFormula cData22032 :=
  (.eq cData22920 cData22790)

def cData22922 : TypedTerm cData22793 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData22923 : TypedTerm cData22793 cData12 :=
  (.snd cData22922)

def cData22924 : TypedTerm cData22793 cData11 :=
  (.snd cData22923)

def cData22925 : TypedTerm cData22793 cData10 :=
  (.snd cData22924)

def cData22926 : TypedTerm cData22793 cData9 :=
  (.snd cData22925)

def cData22927 : TypedTerm cData22793 cData6 :=
  (.app cData22926 cData22798)

def cData22928 : TypedFormula cData22793 :=
  (.eq cData22927 cData22894)

def cData22929 : TypedFormula cData22793 :=
  (.imp cData22830 cData22928)

def cData22930 : TypedFormula cData22792 :=
  (.all cData16 cData22929)

def cData22931 : TypedFormula cData22032 :=
  (.all cData8 cData22930)

def cData22932 : TypedFormula cData22032 :=
  (.conj cData22921 cData22931)

def cData22933 : TypedFormula cData22032 :=
  (.conj cData22918 cData22932)

def cData22934 : TypedFormula cData22032 :=
  (.conj cData22915 cData22933)

def cData22935 : TypedFormula cData22032 :=
  (.conj cData22912 cData22934)

def cData22936 : TypedFormula cData22032 :=
  (.conj cData22693 cData22935)

def cData22937 : TypedFormula cData17147 :=
  (.ex cData5 cData22936)

def cData22938 : TypedFormula cData17147 :=
  (.conj cData22670 cData22937)

def cData22939 : TypedFormula cData17147 :=
  (.conj cData22909 cData22938)

def cData22940 : TypedTerm cData22032 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData22941 : TypedFormula cData22032 :=
  (.eq cData22677 cData22940)

def cData22942 : TypedFormula cData22032 :=
  (.imp cData22693 cData22941)

def cData22943 : TypedFormula cData17147 :=
  (.all cData5 cData22942)

def cData22944 : TypedFormula cData22141 :=
  (.ex cData16 cData22404)

def cData22945 : TypedFormula cData17147 :=
  (.all cData8 cData22944)

def cData22946 : TypedTerm cData22142 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData22947 : TypedTerm cData22142 cData12 :=
  (.snd cData22946)

def cData22948 : TypedTerm cData22142 cData11 :=
  (.snd cData22947)

def cData22949 : TypedTerm cData22142 cData10 :=
  (.snd cData22948)

def cData22950 : TypedTerm cData22142 cData9 :=
  (.snd cData22949)

def cData22951 : TypedTerm cData22142 cData6 :=
  (.app cData22950 cData22147)

def cData22952 : TypedTerm cData22151 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData22953 : TypedTerm cData22151 cData4 :=
  (.ite cData22952 cData22169 cData22174)

def cData22954 : TypedTerm cData22151 cData4 :=
  (.mul cData22153 cData22953)

def cData22955 : TypedTerm cData22149 cData4 :=
  (.sum cData22150 cData22954)

def cData22956 : TypedTerm cData22142 cData6 :=
  (.lam cData22955)

def cData22957 : TypedFormula cData22142 :=
  (.eq cData22951 cData22956)

def cData22958 : TypedFormula cData22141 :=
  (.ex cData16 cData22957)

def cData22959 : TypedFormula cData17147 :=
  (.all cData8 cData22958)

def cData22960 : TypedTerm cData17147 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData22961 : TypedTerm cData17147 cData7 :=
  (.fst cData22960)

def cData22962 : TypedTerm cData22033 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData22963 : TypedTerm cData22033 cData4 :=
  (.ite cData22962 cData22651 cData22656)

def cData22964 : TypedTerm cData22032 cData6 :=
  (.lam cData22963)

def cData22965 : TypedTerm cData17147 cData7 :=
  (.lam cData22964)

def cData22966 : TypedFormula cData17147 :=
  (.eq cData22961 cData22965)

def cData22967 : TypedTerm cData17147 cData11 :=
  (.snd cData22960)

def cData22968 : TypedTerm cData17147 cData4 :=
  (.fst cData22967)

def cData22969 : TypedTerm cData17147 cData4 :=
  (.star cData22968)

def cData22970 : TypedTerm cData17147 cData4 :=
  (.mul cData22969 cData22968)

def cData22971 : TypedFormula cData17147 :=
  (.eq cData22970 cData22663)

def cData22972 : TypedTerm cData17147 cData10 :=
  (.snd cData22967)

def cData22973 : TypedTerm cData17147 cData5 :=
  (.fst cData22972)

def cData22974 : TypedTerm cData17147 cData4 :=
  (.fst cData22973)

def cData22975 : TypedTerm cData17147 cData4 :=
  (.star cData22974)

def cData22976 : TypedTerm cData17147 cData4 :=
  (.mul cData22975 cData22974)

def cData22977 : TypedTerm cData17147 cData4 :=
  (.snd cData22973)

def cData22978 : TypedTerm cData17147 cData4 :=
  (.star cData22977)

def cData22979 : TypedTerm cData17147 cData4 :=
  (.mul cData22978 cData22977)

def cData22980 : TypedTerm cData17147 cData4 :=
  (.add cData22976 cData22979)

def cData22981 : TypedFormula cData17147 :=
  (.eq cData22980 cData22663)

def cData22982 : TypedFormula cData17147 :=
  (.conj cData22971 cData22981)

def cData22983 : TypedFormula cData17147 :=
  (.conj cData22966 cData22982)

def cData22984 : TypedTerm cData22032 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData22985 : TypedTerm cData22032 cData11 :=
  (.snd cData22984)

def cData22986 : TypedTerm cData22032 cData10 :=
  (.snd cData22985)

def cData22987 : TypedTerm cData22032 cData5 :=
  (.fst cData22986)

def cData22988 : TypedTerm cData22032 cData4 :=
  (.fst cData22987)

def cData22989 : TypedTerm cData22032 cData4 :=
  (.star cData22988)

def cData22990 : TypedTerm cData22032 cData4 :=
  (.mul cData22989 cData22678)

def cData22991 : TypedTerm cData22032 cData4 :=
  (.snd cData22987)

def cData22992 : TypedTerm cData22032 cData4 :=
  (.star cData22991)

def cData22993 : TypedTerm cData22032 cData4 :=
  (.mul cData22992 cData22682)

def cData22994 : TypedTerm cData22032 cData4 :=
  (.add cData22990 cData22993)

def cData22995 : TypedFormula cData22032 :=
  (.eq cData22994 cData22685)

def cData22996 : TypedTerm cData22032 cData4 :=
  (.mul cData22988 cData22682)

def cData22997 : TypedTerm cData22032 cData4 :=
  (.mul cData22991 cData22678)

def cData22998 : TypedTerm cData22032 cData4 :=
  (.neg cData22997)

def cData22999 : TypedTerm cData22032 cData4 :=
  (.add cData22996 cData22998)

def cData23000 : TypedTerm cData22032 cData4 :=
  (.fst cData22985)

def cData23001 : TypedFormula cData22032 :=
  (.eq cData22999 cData23000)

def cData23002 : TypedFormula cData22032 :=
  (.conj cData22995 cData23001)

def cData23003 : TypedTerm cData22032 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData23004 : TypedTerm cData22032 cData7 :=
  (.fst cData23003)

def cData23005 : TypedTerm cData22696 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData23006 : TypedTerm cData22696 cData7 :=
  (.fst cData23005)

def cData23007 : TypedTerm cData22696 cData11 :=
  (.snd cData23005)

def cData23008 : TypedTerm cData22696 cData10 :=
  (.snd cData23007)

def cData23009 : TypedTerm cData22696 cData5 :=
  (.fst cData23008)

def cData23010 : TypedTerm cData22696 cData4 :=
  (.fst cData23009)

def cData23011 : TypedTerm cData22696 cData4 :=
  (.mul cData23010 cData22705)

def cData23012 : TypedTerm cData22696 cData4 :=
  (.star cData23010)

def cData23013 : TypedTerm cData22696 cData4 :=
  (.mul cData22704 cData23012)

def cData23014 : TypedTerm cData22696 cData4 :=
  (.neg cData23013)

def cData23015 : TypedTerm cData22696 cData4 :=
  (.add cData23011 cData23014)

def cData23016 : TypedTerm cData22696 cData4 :=
  (.snd cData23009)

def cData23017 : TypedTerm cData22696 cData4 :=
  (.mul cData23016 cData22713)

def cData23018 : TypedTerm cData22696 cData4 :=
  (.star cData23016)

def cData23019 : TypedTerm cData22696 cData4 :=
  (.mul cData22712 cData23018)

def cData23020 : TypedTerm cData22696 cData4 :=
  (.neg cData23019)

def cData23021 : TypedTerm cData22696 cData4 :=
  (.add cData23017 cData23020)

def cData23022 : TypedTerm cData22696 cData4 :=
  (.add cData23015 cData23021)

def cData23023 : TypedTerm cData22696 cData4 :=
  (.add cData23015 cData23022)

def cData23024 : TypedTerm cData22696 cData4 :=
  (.mul cData23023 cData22722)

def cData23025 : TypedTerm cData22696 cData4 :=
  (.mul cData23010 cData22713)

def cData23026 : TypedTerm cData22696 cData4 :=
  (.mul cData22704 cData23018)

def cData23027 : TypedTerm cData22696 cData4 :=
  (.neg cData23026)

def cData23028 : TypedTerm cData22696 cData4 :=
  (.add cData23025 cData23027)

def cData23029 : TypedTerm cData22696 cData4 :=
  (.mul cData23028 cData22728)

def cData23030 : TypedTerm cData22696 cData4 :=
  (.add cData23024 cData23029)

def cData23031 : TypedTerm cData22696 cData4 :=
  (.mul cData23016 cData22705)

def cData23032 : TypedTerm cData22696 cData4 :=
  (.mul cData22712 cData23012)

def cData23033 : TypedTerm cData22696 cData4 :=
  (.neg cData23032)

def cData23034 : TypedTerm cData22696 cData4 :=
  (.add cData23031 cData23033)

def cData23035 : TypedTerm cData22696 cData4 :=
  (.mul cData23034 cData22722)

def cData23036 : TypedTerm cData22696 cData4 :=
  (.add cData23021 cData23022)

def cData23037 : TypedTerm cData22696 cData4 :=
  (.mul cData23036 cData22728)

def cData23038 : TypedTerm cData22696 cData4 :=
  (.add cData23035 cData23037)

def cData23039 : TypedTerm cData22696 cData5 :=
  (.pair cData23030 cData23038)

def cData23040 : TypedTerm cData22696 cData6 :=
  (.app cData23006 cData23039)

def cData23041 : TypedTerm cData22696 cData4 :=
  (.mul cData23023 cData22742)

def cData23042 : TypedTerm cData22696 cData4 :=
  (.mul cData23028 cData22744)

def cData23043 : TypedTerm cData22696 cData4 :=
  (.add cData23041 cData23042)

def cData23044 : TypedTerm cData22696 cData4 :=
  (.mul cData23034 cData22742)

def cData23045 : TypedTerm cData22696 cData4 :=
  (.mul cData23036 cData22744)

def cData23046 : TypedTerm cData22696 cData4 :=
  (.add cData23044 cData23045)

def cData23047 : TypedTerm cData22696 cData5 :=
  (.pair cData23043 cData23046)

def cData23048 : TypedTerm cData22696 cData4 :=
  (.app cData23040 cData23047)

def cData23049 : TypedTerm cData22033 cData6 :=
  (.lam cData23048)

def cData23050 : TypedTerm cData22032 cData7 :=
  (.lam cData23049)

def cData23051 : TypedFormula cData22032 :=
  (.eq cData23004 cData23050)

def cData23052 : TypedTerm cData22032 cData12 :=
  (.snd cData23003)

def cData23053 : TypedTerm cData22032 cData7 :=
  (.fst cData23052)

def cData23054 : TypedFormula cData22032 :=
  (.eq cData23053 cData23004)

def cData23055 : TypedTerm cData22032 cData11 :=
  (.snd cData23052)

def cData23056 : TypedTerm cData22032 cData4 :=
  (.fst cData23055)

def cData23057 : TypedFormula cData22032 :=
  (.eq cData23056 cData23000)

def cData23058 : TypedTerm cData22032 cData10 :=
  (.snd cData23055)

def cData23059 : TypedTerm cData22032 cData5 :=
  (.fst cData23058)

def cData23060 : TypedTerm cData22032 cData4 :=
  (.mul cData22988 cData22763)

def cData23061 : TypedTerm cData22032 cData4 :=
  (.mul cData22678 cData22989)

def cData23062 : TypedTerm cData22032 cData4 :=
  (.neg cData23061)

def cData23063 : TypedTerm cData22032 cData4 :=
  (.add cData23060 cData23062)

def cData23064 : TypedTerm cData22032 cData4 :=
  (.mul cData22991 cData22768)

def cData23065 : TypedTerm cData22032 cData4 :=
  (.mul cData22682 cData22992)

def cData23066 : TypedTerm cData22032 cData4 :=
  (.neg cData23065)

def cData23067 : TypedTerm cData22032 cData4 :=
  (.add cData23064 cData23066)

def cData23068 : TypedTerm cData22032 cData4 :=
  (.add cData23063 cData23067)

def cData23069 : TypedTerm cData22032 cData4 :=
  (.add cData23063 cData23068)

def cData23070 : TypedTerm cData22032 cData4 :=
  (.mul cData23069 cData22988)

def cData23071 : TypedTerm cData22032 cData4 :=
  (.mul cData22988 cData22768)

def cData23072 : TypedTerm cData22032 cData4 :=
  (.mul cData22678 cData22992)

def cData23073 : TypedTerm cData22032 cData4 :=
  (.neg cData23072)

def cData23074 : TypedTerm cData22032 cData4 :=
  (.add cData23071 cData23073)

def cData23075 : TypedTerm cData22032 cData4 :=
  (.mul cData23074 cData22991)

def cData23076 : TypedTerm cData22032 cData4 :=
  (.add cData23070 cData23075)

def cData23077 : TypedTerm cData22032 cData4 :=
  (.mul cData22991 cData22763)

def cData23078 : TypedTerm cData22032 cData4 :=
  (.mul cData22682 cData22989)

def cData23079 : TypedTerm cData22032 cData4 :=
  (.neg cData23078)

def cData23080 : TypedTerm cData22032 cData4 :=
  (.add cData23077 cData23079)

def cData23081 : TypedTerm cData22032 cData4 :=
  (.mul cData23080 cData22988)

def cData23082 : TypedTerm cData22032 cData4 :=
  (.add cData23067 cData23068)

def cData23083 : TypedTerm cData22032 cData4 :=
  (.mul cData23082 cData22991)

def cData23084 : TypedTerm cData22032 cData4 :=
  (.add cData23081 cData23083)

def cData23085 : TypedTerm cData22032 cData5 :=
  (.pair cData23076 cData23084)

def cData23086 : TypedFormula cData22032 :=
  (.eq cData23059 cData23085)

def cData23087 : TypedTerm cData22793 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData23088 : TypedTerm cData22793 cData11 :=
  (.snd cData23087)

def cData23089 : TypedTerm cData22793 cData10 :=
  (.snd cData23088)

def cData23090 : TypedTerm cData22793 cData9 :=
  (.snd cData23089)

def cData23091 : TypedTerm cData22793 cData6 :=
  (.app cData23090 cData22798)

def cData23092 : TypedTerm cData22802 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData23093 : TypedTerm cData22802 cData4 :=
  (.ite cData23092 cData22820 cData22825)

def cData23094 : TypedTerm cData22802 cData4 :=
  (.mul cData22804 cData23093)

def cData23095 : TypedTerm cData22800 cData4 :=
  (.sum cData22801 cData23094)

def cData23096 : TypedTerm cData22793 cData6 :=
  (.lam cData23095)

def cData23097 : TypedFormula cData22793 :=
  (.eq cData23091 cData23096)

def cData23098 : TypedTerm cData22793 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData23099 : TypedTerm cData22793 cData12 :=
  (.snd cData23098)

def cData23100 : TypedTerm cData22793 cData11 :=
  (.snd cData23099)

def cData23101 : TypedTerm cData22793 cData10 :=
  (.snd cData23100)

def cData23102 : TypedTerm cData22793 cData9 :=
  (.snd cData23101)

def cData23103 : TypedTerm cData22793 cData6 :=
  (.app cData23102 cData22798)

def cData23104 : TypedTerm cData22802 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData23105 : TypedTerm cData22802 cData11 :=
  (.snd cData23104)

def cData23106 : TypedTerm cData22802 cData10 :=
  (.snd cData23105)

def cData23107 : TypedTerm cData22802 cData5 :=
  (.fst cData23106)

def cData23108 : TypedTerm cData22802 cData4 :=
  (.fst cData23107)

def cData23109 : TypedTerm cData22802 cData4 :=
  (.mul cData23108 cData22844)

def cData23110 : TypedTerm cData22802 cData4 :=
  (.star cData23108)

def cData23111 : TypedTerm cData22802 cData4 :=
  (.mul cData22843 cData23110)

def cData23112 : TypedTerm cData22802 cData4 :=
  (.neg cData23111)

def cData23113 : TypedTerm cData22802 cData4 :=
  (.add cData23109 cData23112)

def cData23114 : TypedTerm cData22802 cData4 :=
  (.snd cData23107)

def cData23115 : TypedTerm cData22802 cData4 :=
  (.mul cData23114 cData22852)

def cData23116 : TypedTerm cData22802 cData4 :=
  (.star cData23114)

def cData23117 : TypedTerm cData22802 cData4 :=
  (.mul cData22851 cData23116)

def cData23118 : TypedTerm cData22802 cData4 :=
  (.neg cData23117)

def cData23119 : TypedTerm cData22802 cData4 :=
  (.add cData23115 cData23118)

def cData23120 : TypedTerm cData22802 cData4 :=
  (.add cData23113 cData23119)

def cData23121 : TypedTerm cData22802 cData4 :=
  (.add cData23113 cData23120)

def cData23122 : TypedTerm cData22802 cData4 :=
  (.mul cData23121 cData22810)

def cData23123 : TypedTerm cData22802 cData4 :=
  (.mul cData23108 cData22852)

def cData23124 : TypedTerm cData22802 cData4 :=
  (.mul cData22843 cData23116)

def cData23125 : TypedTerm cData22802 cData4 :=
  (.neg cData23124)

def cData23126 : TypedTerm cData22802 cData4 :=
  (.add cData23123 cData23125)

def cData23127 : TypedTerm cData22802 cData4 :=
  (.mul cData23126 cData22814)

def cData23128 : TypedTerm cData22802 cData4 :=
  (.add cData23122 cData23127)

def cData23129 : TypedTerm cData22802 cData4 :=
  (.mul cData23114 cData22844)

def cData23130 : TypedTerm cData22802 cData4 :=
  (.mul cData22851 cData23110)

def cData23131 : TypedTerm cData22802 cData4 :=
  (.neg cData23130)

def cData23132 : TypedTerm cData22802 cData4 :=
  (.add cData23129 cData23131)

def cData23133 : TypedTerm cData22802 cData4 :=
  (.mul cData23132 cData22810)

def cData23134 : TypedTerm cData22802 cData4 :=
  (.add cData23119 cData23120)

def cData23135 : TypedTerm cData22802 cData4 :=
  (.mul cData23134 cData22814)

def cData23136 : TypedTerm cData22802 cData4 :=
  (.add cData23133 cData23135)

def cData23137 : TypedTerm cData22802 cData5 :=
  (.pair cData23128 cData23136)

def cData23138 : TypedTerm cData22802 cData4 :=
  (.fst cData23137)

def cData23139 : TypedTerm cData22802 cData4 :=
  (.star cData23138)

def cData23140 : TypedTerm cData22802 cData4 :=
  (.mul cData22808 cData23139)

def cData23141 : TypedTerm cData22802 cData4 :=
  (.snd cData23137)

def cData23142 : TypedTerm cData22802 cData4 :=
  (.star cData23141)

def cData23143 : TypedTerm cData22802 cData4 :=
  (.mul cData22813 cData23142)

def cData23144 : TypedTerm cData22802 cData4 :=
  (.add cData23140 cData23143)

def cData23145 : TypedTerm cData22802 cData4 :=
  (.add cData22806 cData23144)

def cData23146 : TypedTerm cData22802 cData4 :=
  (.mul cData23145 cData23145)

def cData23147 : TypedTerm cData22802 cData4 :=
  (.mul cData23146 cData23145)

def cData23148 : TypedTerm cData22802 cData4 :=
  (.neg cData23144)

def cData23149 : TypedTerm cData22802 cData4 :=
  (.add cData22806 cData23148)

def cData23150 : TypedTerm cData22802 cData4 :=
  (.mul cData23149 cData23149)

def cData23151 : TypedTerm cData22802 cData4 :=
  (.mul cData23150 cData23149)

def cData23152 : TypedTerm cData22802 cData4 :=
  (.inv cData23151)

def cData23153 : TypedTerm cData22802 cData4 :=
  (.ite cData23092 cData23147 cData23152)

def cData23154 : TypedTerm cData22802 cData4 :=
  (.mul cData22804 cData23153)

def cData23155 : TypedTerm cData22800 cData4 :=
  (.sum cData22801 cData23154)

def cData23156 : TypedTerm cData22793 cData6 :=
  (.lam cData23155)

def cData23157 : TypedFormula cData22793 :=
  (.eq cData23103 cData23156)

def cData23158 : TypedFormula cData22793 :=
  (.imp cData23097 cData23157)

def cData23159 : TypedFormula cData22792 :=
  (.all cData16 cData23158)

def cData23160 : TypedFormula cData22032 :=
  (.all cData8 cData23159)

def cData23161 : TypedFormula cData22032 :=
  (.conj cData23086 cData23160)

def cData23162 : TypedFormula cData22032 :=
  (.conj cData23057 cData23161)

def cData23163 : TypedFormula cData22032 :=
  (.conj cData23054 cData23162)

def cData23164 : TypedFormula cData22032 :=
  (.conj cData23051 cData23163)

def cData23165 : TypedFormula cData22032 :=
  (.conj cData23002 cData23164)

def cData23166 : TypedFormula cData17147 :=
  (.ex cData5 cData23165)

def cData23167 : TypedFormula cData17147 :=
  (.conj cData22983 cData23166)

def cData23168 : TypedFormula cData17147 :=
  (.conj cData22959 cData23167)

def cData23169 : TypedTerm cData17147 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData23170 : TypedTerm cData17147 cData4 :=
  (.fst cData23169)

def cData23171 : TypedTerm cData17147 cData4 :=
  (.mul cData22975 cData23170)

def cData23172 : TypedTerm cData17147 cData4 :=
  (.snd cData23169)

def cData23173 : TypedTerm cData17147 cData4 :=
  (.mul cData22978 cData23172)

def cData23174 : TypedTerm cData17147 cData4 :=
  (.add cData23171 cData23173)

def cData23175 : TypedFormula cData17147 :=
  (.eq cData23174 cData22294)

def cData23176 : TypedTerm cData17147 cData4 :=
  (.mul cData22974 cData23172)

def cData23177 : TypedTerm cData17147 cData4 :=
  (.mul cData22977 cData23170)

def cData23178 : TypedTerm cData17147 cData4 :=
  (.neg cData23177)

def cData23179 : TypedTerm cData17147 cData4 :=
  (.add cData23176 cData23178)

def cData23180 : TypedFormula cData17147 :=
  (.eq cData23179 cData22968)

def cData23181 : TypedFormula cData17147 :=
  (.conj cData23175 cData23180)

def cData23182 : TypedTerm cData22032 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData23183 : TypedFormula cData22032 :=
  (.eq cData22677 cData23182)

def cData23184 : TypedFormula cData22032 :=
  (.imp cData23002 cData23183)

def cData23185 : TypedFormula cData17147 :=
  (.all cData5 cData23184)

def cData23186 : TypedFormula cData17147 :=
  (.conj cData23181 cData23185)

def cData23187 : TypedTerm cData22142 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData23188 : TypedTerm cData22142 cData11 :=
  (.snd cData23187)

def cData23189 : TypedTerm cData22142 cData10 :=
  (.snd cData23188)

def cData23190 : TypedTerm cData22142 cData9 :=
  (.snd cData23189)

def cData23191 : TypedTerm cData22142 cData6 :=
  (.app cData23190 cData22147)

def cData23192 : TypedFormula cData22142 :=
  (.eq cData23191 cData22956)

def cData23193 : TypedFormula cData22141 :=
  (.ex cData16 cData23192)

def cData23194 : TypedFormula cData17147 :=
  (.all cData8 cData23193)

def cData23195 : TypedFormula cData17147 :=
  (.conj cData23194 cData22983)

def cData23196 : List (TypedFormula cData17147) :=
  [cData22251, cData22277, cData22279, cData22477, cData22637, cData22906, cData22939, cData22943, cData22945, cData23168, cData23186, cData23195]

def cData23197 : TypedTerm cData17147 cData9 :=
  (.snd cData22261)

def cData23198 : TypedTerm cData17147 cData8 :=
  (.bound .zero)

def cData23199 : TypedTerm cData17147 cData6 :=
  (.app cData23197 cData23198)

def cData23200 : TypedTerm cData17147 cData9 :=
  (.snd cData22101)

def cData23201 : TypedTerm cData17147 cData6 :=
  (.app cData23200 cData23198)

def cData23202 : TypedFormula cData17147 :=
  (.eq cData23199 cData23201)

def cProof285 : P :=
  (.hyp 2)

theorem cAccepted285 : checkTyped inferRule cData17147 cData23196 cData22279 cProof285 = true :=
  by decide +kernel

def cData23203 : Σ a, TypedTerm cData17147 a :=
  ⟨.index, cData23198⟩

def cData23204 : Formula :=
  (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.bound 6)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 9) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))

def cProof286 : P :=
  (.allElim .index cData23204 cData5533 cProof285)

theorem cAccepted286 : checkTyped inferRule cData17147 cData23196 cData17186 cProof286 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData17147 cData23196 .index cData23204 cData5533 cData17186 cData22278 cData23203 cData23198 cProof285 (by rfl) (by rfl) (by rfl) cAccepted285 (by rfl))

def cData23205 : TypedTerm cData17148 cData7 :=
  (.fst cData17383)

def cData23206 : List Ty :=
  [cData5, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23207 : TypedTerm cData23206 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData23208 : TypedTerm cData23206 cData7 :=
  (.fst cData23207)

def cData23209 : TypedTerm cData23206 cData11 :=
  (.snd cData23207)

def cData23210 : TypedTerm cData23206 cData10 :=
  (.snd cData23209)

def cData23211 : TypedTerm cData23206 cData5 :=
  (.fst cData23210)

def cData23212 : TypedTerm cData23206 cData4 :=
  (.fst cData23211)

def cData23213 : TypedTerm cData23206 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData23214 : TypedTerm cData23206 cData4 :=
  (.fst cData23213)

def cData23215 : TypedTerm cData23206 cData4 :=
  (.star cData23214)

def cData23216 : TypedTerm cData23206 cData4 :=
  (.mul cData23212 cData23215)

def cData23217 : TypedTerm cData23206 cData4 :=
  (.star cData23212)

def cData23218 : TypedTerm cData23206 cData4 :=
  (.mul cData23214 cData23217)

def cData23219 : TypedTerm cData23206 cData4 :=
  (.neg cData23218)

def cData23220 : TypedTerm cData23206 cData4 :=
  (.add cData23216 cData23219)

def cData23221 : TypedTerm cData23206 cData4 :=
  (.snd cData23211)

def cData23222 : TypedTerm cData23206 cData4 :=
  (.snd cData23213)

def cData23223 : TypedTerm cData23206 cData4 :=
  (.star cData23222)

def cData23224 : TypedTerm cData23206 cData4 :=
  (.mul cData23221 cData23223)

def cData23225 : TypedTerm cData23206 cData4 :=
  (.star cData23221)

def cData23226 : TypedTerm cData23206 cData4 :=
  (.mul cData23222 cData23225)

def cData23227 : TypedTerm cData23206 cData4 :=
  (.neg cData23226)

def cData23228 : TypedTerm cData23206 cData4 :=
  (.add cData23224 cData23227)

def cData23229 : TypedTerm cData23206 cData4 :=
  (.add cData23220 cData23228)

def cData23230 : TypedTerm cData23206 cData4 :=
  (.add cData23220 cData23229)

def cData23231 : TypedTerm cData23206 cData5 :=
  (.bound (.succ .zero))

def cData23232 : TypedTerm cData23206 cData4 :=
  (.fst cData23231)

def cData23233 : TypedTerm cData23206 cData4 :=
  (.mul cData23230 cData23232)

def cData23234 : TypedTerm cData23206 cData4 :=
  (.mul cData23212 cData23223)

def cData23235 : TypedTerm cData23206 cData4 :=
  (.mul cData23214 cData23225)

def cData23236 : TypedTerm cData23206 cData4 :=
  (.neg cData23235)

def cData23237 : TypedTerm cData23206 cData4 :=
  (.add cData23234 cData23236)

def cData23238 : TypedTerm cData23206 cData4 :=
  (.snd cData23231)

def cData23239 : TypedTerm cData23206 cData4 :=
  (.mul cData23237 cData23238)

def cData23240 : TypedTerm cData23206 cData4 :=
  (.add cData23233 cData23239)

def cData23241 : TypedTerm cData23206 cData4 :=
  (.mul cData23221 cData23215)

def cData23242 : TypedTerm cData23206 cData4 :=
  (.mul cData23222 cData23217)

def cData23243 : TypedTerm cData23206 cData4 :=
  (.neg cData23242)

def cData23244 : TypedTerm cData23206 cData4 :=
  (.add cData23241 cData23243)

def cData23245 : TypedTerm cData23206 cData4 :=
  (.mul cData23244 cData23232)

def cData23246 : TypedTerm cData23206 cData4 :=
  (.add cData23228 cData23229)

def cData23247 : TypedTerm cData23206 cData4 :=
  (.mul cData23246 cData23238)

def cData23248 : TypedTerm cData23206 cData4 :=
  (.add cData23245 cData23247)

def cData23249 : TypedTerm cData23206 cData5 :=
  (.pair cData23240 cData23248)

def cData23250 : TypedTerm cData23206 cData6 :=
  (.app cData23208 cData23249)

def cData23251 : TypedTerm cData23206 cData5 :=
  (.bound .zero)

def cData23252 : TypedTerm cData23206 cData4 :=
  (.fst cData23251)

def cData23253 : TypedTerm cData23206 cData4 :=
  (.mul cData23230 cData23252)

def cData23254 : TypedTerm cData23206 cData4 :=
  (.snd cData23251)

def cData23255 : TypedTerm cData23206 cData4 :=
  (.mul cData23237 cData23254)

def cData23256 : TypedTerm cData23206 cData4 :=
  (.add cData23253 cData23255)

def cData23257 : TypedTerm cData23206 cData4 :=
  (.mul cData23244 cData23252)

def cData23258 : TypedTerm cData23206 cData4 :=
  (.mul cData23246 cData23254)

def cData23259 : TypedTerm cData23206 cData4 :=
  (.add cData23257 cData23258)

def cData23260 : TypedTerm cData23206 cData5 :=
  (.pair cData23256 cData23259)

def cData23261 : TypedTerm cData23206 cData4 :=
  (.app cData23250 cData23260)

def cData23262 : TypedTerm cData17155 cData6 :=
  (.lam cData23261)

def cData23263 : TypedTerm cData17148 cData7 :=
  (.lam cData23262)

def cData23264 : TypedFormula cData17148 :=
  (.eq cData23205 cData23263)

def cData23265 : TypedTerm cData17148 cData7 :=
  (.fst cData17384)

def cData23266 : TypedFormula cData17148 :=
  (.eq cData23265 cData23205)

def cData23267 : TypedTerm cData17148 cData4 :=
  (.fst cData17385)

def cData23268 : TypedTerm cData17148 cData4 :=
  (.fst cData17150)

def cData23269 : TypedFormula cData17148 :=
  (.eq cData23267 cData23268)

def cData23270 : TypedTerm cData17148 cData5 :=
  (.fst cData17386)

def cData23271 : TypedTerm cData17148 cData5 :=
  (.fst cData17151)

def cData23272 : TypedTerm cData17148 cData4 :=
  (.fst cData23271)

def cData23273 : TypedTerm cData17148 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData23274 : TypedTerm cData17148 cData4 :=
  (.fst cData23273)

def cData23275 : TypedTerm cData17148 cData4 :=
  (.star cData23274)

def cData23276 : TypedTerm cData17148 cData4 :=
  (.mul cData23272 cData23275)

def cData23277 : TypedTerm cData17148 cData4 :=
  (.star cData23272)

def cData23278 : TypedTerm cData17148 cData4 :=
  (.mul cData23274 cData23277)

def cData23279 : TypedTerm cData17148 cData4 :=
  (.neg cData23278)

def cData23280 : TypedTerm cData17148 cData4 :=
  (.add cData23276 cData23279)

def cData23281 : TypedTerm cData17148 cData4 :=
  (.snd cData23271)

def cData23282 : TypedTerm cData17148 cData4 :=
  (.snd cData23273)

def cData23283 : TypedTerm cData17148 cData4 :=
  (.star cData23282)

def cData23284 : TypedTerm cData17148 cData4 :=
  (.mul cData23281 cData23283)

def cData23285 : TypedTerm cData17148 cData4 :=
  (.star cData23281)

def cData23286 : TypedTerm cData17148 cData4 :=
  (.mul cData23282 cData23285)

def cData23287 : TypedTerm cData17148 cData4 :=
  (.neg cData23286)

def cData23288 : TypedTerm cData17148 cData4 :=
  (.add cData23284 cData23287)

def cData23289 : TypedTerm cData17148 cData4 :=
  (.add cData23280 cData23288)

def cData23290 : TypedTerm cData17148 cData4 :=
  (.add cData23280 cData23289)

def cData23291 : TypedTerm cData17148 cData4 :=
  (.mul cData23290 cData23272)

def cData23292 : TypedTerm cData17148 cData4 :=
  (.mul cData23272 cData23283)

def cData23293 : TypedTerm cData17148 cData4 :=
  (.mul cData23274 cData23285)

def cData23294 : TypedTerm cData17148 cData4 :=
  (.neg cData23293)

def cData23295 : TypedTerm cData17148 cData4 :=
  (.add cData23292 cData23294)

def cData23296 : TypedTerm cData17148 cData4 :=
  (.mul cData23295 cData23281)

def cData23297 : TypedTerm cData17148 cData4 :=
  (.add cData23291 cData23296)

def cData23298 : TypedTerm cData17148 cData4 :=
  (.mul cData23281 cData23275)

def cData23299 : TypedTerm cData17148 cData4 :=
  (.mul cData23282 cData23277)

def cData23300 : TypedTerm cData17148 cData4 :=
  (.neg cData23299)

def cData23301 : TypedTerm cData17148 cData4 :=
  (.add cData23298 cData23300)

def cData23302 : TypedTerm cData17148 cData4 :=
  (.mul cData23301 cData23272)

def cData23303 : TypedTerm cData17148 cData4 :=
  (.add cData23288 cData23289)

def cData23304 : TypedTerm cData17148 cData4 :=
  (.mul cData23303 cData23281)

def cData23305 : TypedTerm cData17148 cData4 :=
  (.add cData23302 cData23304)

def cData23306 : TypedTerm cData17148 cData5 :=
  (.pair cData23297 cData23305)

def cData23307 : TypedFormula cData17148 :=
  (.eq cData23270 cData23306)

def cData23308 : List Ty :=
  [cData8, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23309 : List Ty :=
  [cData16, cData8, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23310 : TypedTerm cData23309 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData23311 : TypedTerm cData23309 cData11 :=
  (.snd cData23310)

def cData23312 : TypedTerm cData23309 cData10 :=
  (.snd cData23311)

def cData23313 : TypedTerm cData23309 cData9 :=
  (.snd cData23312)

def cData23314 : TypedTerm cData23309 cData8 :=
  (.bound (.succ .zero))

def cData23315 : TypedTerm cData23309 cData6 :=
  (.app cData23313 cData23314)

def cData23316 : List Ty :=
  [cData5, cData16, cData8, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23317 : TypedTerm cData23316 cData16 :=
  (.bound (.succ .zero))

def cData23318 : List Ty :=
  [cData15, cData5, cData16, cData8, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23319 : TypedTerm cData23318 cData15 :=
  (.bound .zero)

def cData23320 : TypedTerm cData23318 cData4 :=
  (.fst cData23319)

def cData23321 : TypedTerm cData23318 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData23322 : TypedTerm cData23318 cData4 :=
  .one

def cData23323 : TypedTerm cData23318 cData5 :=
  (.bound (.succ .zero))

def cData23324 : TypedTerm cData23318 cData4 :=
  (.fst cData23323)

def cData23325 : TypedTerm cData23318 cData5 :=
  (.snd cData23319)

def cData23326 : TypedTerm cData23318 cData4 :=
  (.fst cData23325)

def cData23327 : TypedTerm cData23318 cData4 :=
  (.star cData23326)

def cData23328 : TypedTerm cData23318 cData4 :=
  (.mul cData23324 cData23327)

def cData23329 : TypedTerm cData23318 cData4 :=
  (.snd cData23323)

def cData23330 : TypedTerm cData23318 cData4 :=
  (.snd cData23325)

def cData23331 : TypedTerm cData23318 cData4 :=
  (.star cData23330)

def cData23332 : TypedTerm cData23318 cData4 :=
  (.mul cData23329 cData23331)

def cData23333 : TypedTerm cData23318 cData4 :=
  (.add cData23328 cData23332)

def cData23334 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23333)

def cData23335 : TypedTerm cData23318 cData4 :=
  (.mul cData23334 cData23334)

def cData23336 : TypedTerm cData23318 cData4 :=
  (.mul cData23335 cData23334)

def cData23337 : TypedTerm cData23318 cData4 :=
  (.neg cData23333)

def cData23338 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23337)

def cData23339 : TypedTerm cData23318 cData4 :=
  (.mul cData23338 cData23338)

def cData23340 : TypedTerm cData23318 cData4 :=
  (.mul cData23339 cData23338)

def cData23341 : TypedTerm cData23318 cData4 :=
  (.inv cData23340)

def cData23342 : TypedTerm cData23318 cData4 :=
  (.ite cData23321 cData23336 cData23341)

def cData23343 : TypedTerm cData23318 cData4 :=
  (.mul cData23320 cData23342)

def cData23344 : TypedTerm cData23316 cData4 :=
  (.sum cData23317 cData23343)

def cData23345 : TypedTerm cData23309 cData6 :=
  (.lam cData23344)

def cData23346 : TypedFormula cData23309 :=
  (.eq cData23315 cData23345)

def cData23347 : TypedTerm cData23309 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData23348 : TypedTerm cData23309 cData12 :=
  (.snd cData23347)

def cData23349 : TypedTerm cData23309 cData11 :=
  (.snd cData23348)

def cData23350 : TypedTerm cData23309 cData10 :=
  (.snd cData23349)

def cData23351 : TypedTerm cData23309 cData9 :=
  (.snd cData23350)

def cData23352 : TypedTerm cData23309 cData6 :=
  (.app cData23351 cData23314)

def cData23353 : TypedTerm cData23318 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData23354 : TypedTerm cData23318 cData11 :=
  (.snd cData23353)

def cData23355 : TypedTerm cData23318 cData10 :=
  (.snd cData23354)

def cData23356 : TypedTerm cData23318 cData5 :=
  (.fst cData23355)

def cData23357 : TypedTerm cData23318 cData4 :=
  (.fst cData23356)

def cData23358 : TypedTerm cData23318 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData23359 : TypedTerm cData23318 cData4 :=
  (.fst cData23358)

def cData23360 : TypedTerm cData23318 cData4 :=
  (.star cData23359)

def cData23361 : TypedTerm cData23318 cData4 :=
  (.mul cData23357 cData23360)

def cData23362 : TypedTerm cData23318 cData4 :=
  (.star cData23357)

def cData23363 : TypedTerm cData23318 cData4 :=
  (.mul cData23359 cData23362)

def cData23364 : TypedTerm cData23318 cData4 :=
  (.neg cData23363)

def cData23365 : TypedTerm cData23318 cData4 :=
  (.add cData23361 cData23364)

def cData23366 : TypedTerm cData23318 cData4 :=
  (.snd cData23356)

def cData23367 : TypedTerm cData23318 cData4 :=
  (.snd cData23358)

def cData23368 : TypedTerm cData23318 cData4 :=
  (.star cData23367)

def cData23369 : TypedTerm cData23318 cData4 :=
  (.mul cData23366 cData23368)

def cData23370 : TypedTerm cData23318 cData4 :=
  (.star cData23366)

def cData23371 : TypedTerm cData23318 cData4 :=
  (.mul cData23367 cData23370)

def cData23372 : TypedTerm cData23318 cData4 :=
  (.neg cData23371)

def cData23373 : TypedTerm cData23318 cData4 :=
  (.add cData23369 cData23372)

def cData23374 : TypedTerm cData23318 cData4 :=
  (.add cData23365 cData23373)

def cData23375 : TypedTerm cData23318 cData4 :=
  (.add cData23365 cData23374)

def cData23376 : TypedTerm cData23318 cData4 :=
  (.mul cData23375 cData23326)

def cData23377 : TypedTerm cData23318 cData4 :=
  (.mul cData23357 cData23368)

def cData23378 : TypedTerm cData23318 cData4 :=
  (.mul cData23359 cData23370)

def cData23379 : TypedTerm cData23318 cData4 :=
  (.neg cData23378)

def cData23380 : TypedTerm cData23318 cData4 :=
  (.add cData23377 cData23379)

def cData23381 : TypedTerm cData23318 cData4 :=
  (.mul cData23380 cData23330)

def cData23382 : TypedTerm cData23318 cData4 :=
  (.add cData23376 cData23381)

def cData23383 : TypedTerm cData23318 cData4 :=
  (.mul cData23366 cData23360)

def cData23384 : TypedTerm cData23318 cData4 :=
  (.mul cData23367 cData23362)

def cData23385 : TypedTerm cData23318 cData4 :=
  (.neg cData23384)

def cData23386 : TypedTerm cData23318 cData4 :=
  (.add cData23383 cData23385)

def cData23387 : TypedTerm cData23318 cData4 :=
  (.mul cData23386 cData23326)

def cData23388 : TypedTerm cData23318 cData4 :=
  (.add cData23373 cData23374)

def cData23389 : TypedTerm cData23318 cData4 :=
  (.mul cData23388 cData23330)

def cData23390 : TypedTerm cData23318 cData4 :=
  (.add cData23387 cData23389)

def cData23391 : TypedTerm cData23318 cData5 :=
  (.pair cData23382 cData23390)

def cData23392 : TypedTerm cData23318 cData4 :=
  (.fst cData23391)

def cData23393 : TypedTerm cData23318 cData4 :=
  (.star cData23392)

def cData23394 : TypedTerm cData23318 cData4 :=
  (.mul cData23324 cData23393)

def cData23395 : TypedTerm cData23318 cData4 :=
  (.snd cData23391)

def cData23396 : TypedTerm cData23318 cData4 :=
  (.star cData23395)

def cData23397 : TypedTerm cData23318 cData4 :=
  (.mul cData23329 cData23396)

def cData23398 : TypedTerm cData23318 cData4 :=
  (.add cData23394 cData23397)

def cData23399 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23398)

def cData23400 : TypedTerm cData23318 cData4 :=
  (.mul cData23399 cData23399)

def cData23401 : TypedTerm cData23318 cData4 :=
  (.mul cData23400 cData23399)

def cData23402 : TypedTerm cData23318 cData4 :=
  (.neg cData23398)

def cData23403 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23402)

def cData23404 : TypedTerm cData23318 cData4 :=
  (.mul cData23403 cData23403)

def cData23405 : TypedTerm cData23318 cData4 :=
  (.mul cData23404 cData23403)

def cData23406 : TypedTerm cData23318 cData4 :=
  (.inv cData23405)

def cData23407 : TypedTerm cData23318 cData4 :=
  (.ite cData23321 cData23401 cData23406)

def cData23408 : TypedTerm cData23318 cData4 :=
  (.mul cData23320 cData23407)

def cData23409 : TypedTerm cData23316 cData4 :=
  (.sum cData23317 cData23408)

def cData23410 : TypedTerm cData23309 cData6 :=
  (.lam cData23409)

def cData23411 : TypedFormula cData23309 :=
  (.eq cData23352 cData23410)

def cData23412 : TypedFormula cData23309 :=
  (.imp cData23346 cData23411)

def cData23413 : TypedFormula cData23308 :=
  (.all cData16 cData23412)

def cData23414 : TypedFormula cData17148 :=
  (.all cData8 cData23413)

def cData23415 : TypedFormula cData17148 :=
  (.conj cData23307 cData23414)

def cData23416 : TypedFormula cData17148 :=
  (.conj cData23269 cData23415)

def cData23417 : TypedFormula cData17148 :=
  (.conj cData23266 cData23416)

def cData23418 : TypedFormula cData17148 :=
  (.conj cData23264 cData23417)

def cData23419 : TypedTerm cData17148 cData7 :=
  (.fst cData17299)

def cData23420 : TypedFormula cData17148 :=
  (.eq cData23419 cData23263)

def cData23421 : TypedTerm cData17148 cData7 :=
  (.fst cData17300)

def cData23422 : TypedFormula cData17148 :=
  (.eq cData23421 cData23419)

def cData23423 : TypedTerm cData17148 cData4 :=
  (.fst cData17301)

def cData23424 : TypedFormula cData17148 :=
  (.eq cData23423 cData23268)

def cData23425 : TypedTerm cData17148 cData5 :=
  (.fst cData17302)

def cData23426 : TypedFormula cData17148 :=
  (.eq cData23425 cData23306)

def cData23427 : TypedTerm cData23309 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData23428 : TypedTerm cData23309 cData12 :=
  (.snd cData23427)

def cData23429 : TypedTerm cData23309 cData11 :=
  (.snd cData23428)

def cData23430 : TypedTerm cData23309 cData10 :=
  (.snd cData23429)

def cData23431 : TypedTerm cData23309 cData9 :=
  (.snd cData23430)

def cData23432 : TypedTerm cData23309 cData6 :=
  (.app cData23431 cData23314)

def cData23433 : TypedFormula cData23309 :=
  (.eq cData23432 cData23410)

def cData23434 : TypedFormula cData23309 :=
  (.imp cData23346 cData23433)

def cData23435 : TypedFormula cData23308 :=
  (.all cData16 cData23434)

def cData23436 : TypedFormula cData17148 :=
  (.all cData8 cData23435)

def cData23437 : TypedFormula cData17148 :=
  (.conj cData23426 cData23436)

def cData23438 : TypedFormula cData17148 :=
  (.conj cData23424 cData23437)

def cData23439 : TypedFormula cData17148 :=
  (.conj cData23422 cData23438)

def cData23440 : TypedFormula cData17148 :=
  (.conj cData23420 cData23439)

def cData23441 : TypedFormula cData23308 :=
  (.ex cData16 cData23346)

def cData23442 : TypedFormula cData17148 :=
  (.all cData8 cData23441)

def cData23443 : TypedTerm cData17148 cData5 :=
  (.fst cData21187)

def cData23444 : TypedTerm cData17148 cData4 :=
  (.fst cData23443)

def cData23445 : TypedTerm cData17148 cData4 :=
  (.star cData23444)

def cData23446 : TypedTerm cData17148 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData23447 : TypedTerm cData17148 cData4 :=
  (.fst cData23446)

def cData23448 : TypedTerm cData17148 cData4 :=
  (.mul cData23445 cData23447)

def cData23449 : TypedTerm cData17148 cData4 :=
  (.snd cData23443)

def cData23450 : TypedTerm cData17148 cData4 :=
  (.star cData23449)

def cData23451 : TypedTerm cData17148 cData4 :=
  (.snd cData23446)

def cData23452 : TypedTerm cData17148 cData4 :=
  (.mul cData23450 cData23451)

def cData23453 : TypedTerm cData17148 cData4 :=
  (.add cData23448 cData23452)

def cData23454 : TypedTerm cData17148 cData4 :=
  .zero

def cData23455 : TypedFormula cData17148 :=
  (.eq cData23453 cData23454)

def cData23456 : TypedTerm cData17148 cData4 :=
  (.mul cData23444 cData23451)

def cData23457 : TypedTerm cData17148 cData4 :=
  (.mul cData23449 cData23447)

def cData23458 : TypedTerm cData17148 cData4 :=
  (.neg cData23457)

def cData23459 : TypedTerm cData17148 cData4 :=
  (.add cData23456 cData23458)

def cData23460 : TypedTerm cData17148 cData4 :=
  (.fst cData21186)

def cData23461 : TypedFormula cData17148 :=
  (.eq cData23459 cData23460)

def cData23462 : TypedFormula cData17148 :=
  (.conj cData23455 cData23461)

def cData23463 : TypedTerm cData17148 cData7 :=
  (.fst cData21196)

def cData23464 : TypedTerm cData23206 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData23465 : TypedTerm cData23206 cData7 :=
  (.fst cData23464)

def cData23466 : TypedTerm cData23206 cData11 :=
  (.snd cData23464)

def cData23467 : TypedTerm cData23206 cData10 :=
  (.snd cData23466)

def cData23468 : TypedTerm cData23206 cData5 :=
  (.fst cData23467)

def cData23469 : TypedTerm cData23206 cData4 :=
  (.fst cData23468)

def cData23470 : TypedTerm cData23206 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData23471 : TypedTerm cData23206 cData4 :=
  (.fst cData23470)

def cData23472 : TypedTerm cData23206 cData4 :=
  (.star cData23471)

def cData23473 : TypedTerm cData23206 cData4 :=
  (.mul cData23469 cData23472)

def cData23474 : TypedTerm cData23206 cData4 :=
  (.star cData23469)

def cData23475 : TypedTerm cData23206 cData4 :=
  (.mul cData23471 cData23474)

def cData23476 : TypedTerm cData23206 cData4 :=
  (.neg cData23475)

def cData23477 : TypedTerm cData23206 cData4 :=
  (.add cData23473 cData23476)

def cData23478 : TypedTerm cData23206 cData4 :=
  (.snd cData23468)

def cData23479 : TypedTerm cData23206 cData4 :=
  (.snd cData23470)

def cData23480 : TypedTerm cData23206 cData4 :=
  (.star cData23479)

def cData23481 : TypedTerm cData23206 cData4 :=
  (.mul cData23478 cData23480)

def cData23482 : TypedTerm cData23206 cData4 :=
  (.star cData23478)

def cData23483 : TypedTerm cData23206 cData4 :=
  (.mul cData23479 cData23482)

def cData23484 : TypedTerm cData23206 cData4 :=
  (.neg cData23483)

def cData23485 : TypedTerm cData23206 cData4 :=
  (.add cData23481 cData23484)

def cData23486 : TypedTerm cData23206 cData4 :=
  (.add cData23477 cData23485)

def cData23487 : TypedTerm cData23206 cData4 :=
  (.add cData23477 cData23486)

def cData23488 : TypedTerm cData23206 cData4 :=
  (.mul cData23487 cData23232)

def cData23489 : TypedTerm cData23206 cData4 :=
  (.mul cData23469 cData23480)

def cData23490 : TypedTerm cData23206 cData4 :=
  (.mul cData23471 cData23482)

def cData23491 : TypedTerm cData23206 cData4 :=
  (.neg cData23490)

def cData23492 : TypedTerm cData23206 cData4 :=
  (.add cData23489 cData23491)

def cData23493 : TypedTerm cData23206 cData4 :=
  (.mul cData23492 cData23238)

def cData23494 : TypedTerm cData23206 cData4 :=
  (.add cData23488 cData23493)

def cData23495 : TypedTerm cData23206 cData4 :=
  (.mul cData23478 cData23472)

def cData23496 : TypedTerm cData23206 cData4 :=
  (.mul cData23479 cData23474)

def cData23497 : TypedTerm cData23206 cData4 :=
  (.neg cData23496)

def cData23498 : TypedTerm cData23206 cData4 :=
  (.add cData23495 cData23497)

def cData23499 : TypedTerm cData23206 cData4 :=
  (.mul cData23498 cData23232)

def cData23500 : TypedTerm cData23206 cData4 :=
  (.add cData23485 cData23486)

def cData23501 : TypedTerm cData23206 cData4 :=
  (.mul cData23500 cData23238)

def cData23502 : TypedTerm cData23206 cData4 :=
  (.add cData23499 cData23501)

def cData23503 : TypedTerm cData23206 cData5 :=
  (.pair cData23494 cData23502)

def cData23504 : TypedTerm cData23206 cData6 :=
  (.app cData23465 cData23503)

def cData23505 : TypedTerm cData23206 cData4 :=
  (.mul cData23487 cData23252)

def cData23506 : TypedTerm cData23206 cData4 :=
  (.mul cData23492 cData23254)

def cData23507 : TypedTerm cData23206 cData4 :=
  (.add cData23505 cData23506)

def cData23508 : TypedTerm cData23206 cData4 :=
  (.mul cData23498 cData23252)

def cData23509 : TypedTerm cData23206 cData4 :=
  (.mul cData23500 cData23254)

def cData23510 : TypedTerm cData23206 cData4 :=
  (.add cData23508 cData23509)

def cData23511 : TypedTerm cData23206 cData5 :=
  (.pair cData23507 cData23510)

def cData23512 : TypedTerm cData23206 cData4 :=
  (.app cData23504 cData23511)

def cData23513 : TypedTerm cData17155 cData6 :=
  (.lam cData23512)

def cData23514 : TypedTerm cData17148 cData7 :=
  (.lam cData23513)

def cData23515 : TypedFormula cData17148 :=
  (.eq cData23463 cData23514)

def cData23516 : TypedTerm cData17148 cData7 :=
  (.fst cData21197)

def cData23517 : TypedFormula cData17148 :=
  (.eq cData23516 cData23463)

def cData23518 : TypedTerm cData17148 cData4 :=
  (.fst cData21198)

def cData23519 : TypedFormula cData17148 :=
  (.eq cData23518 cData23460)

def cData23520 : TypedTerm cData17148 cData5 :=
  (.fst cData21199)

def cData23521 : TypedTerm cData17148 cData4 :=
  (.star cData23447)

def cData23522 : TypedTerm cData17148 cData4 :=
  (.mul cData23444 cData23521)

def cData23523 : TypedTerm cData17148 cData4 :=
  (.mul cData23447 cData23445)

def cData23524 : TypedTerm cData17148 cData4 :=
  (.neg cData23523)

def cData23525 : TypedTerm cData17148 cData4 :=
  (.add cData23522 cData23524)

def cData23526 : TypedTerm cData17148 cData4 :=
  (.star cData23451)

def cData23527 : TypedTerm cData17148 cData4 :=
  (.mul cData23449 cData23526)

def cData23528 : TypedTerm cData17148 cData4 :=
  (.mul cData23451 cData23450)

def cData23529 : TypedTerm cData17148 cData4 :=
  (.neg cData23528)

def cData23530 : TypedTerm cData17148 cData4 :=
  (.add cData23527 cData23529)

def cData23531 : TypedTerm cData17148 cData4 :=
  (.add cData23525 cData23530)

def cData23532 : TypedTerm cData17148 cData4 :=
  (.add cData23525 cData23531)

def cData23533 : TypedTerm cData17148 cData4 :=
  (.mul cData23532 cData23444)

def cData23534 : TypedTerm cData17148 cData4 :=
  (.mul cData23444 cData23526)

def cData23535 : TypedTerm cData17148 cData4 :=
  (.mul cData23447 cData23450)

def cData23536 : TypedTerm cData17148 cData4 :=
  (.neg cData23535)

def cData23537 : TypedTerm cData17148 cData4 :=
  (.add cData23534 cData23536)

def cData23538 : TypedTerm cData17148 cData4 :=
  (.mul cData23537 cData23449)

def cData23539 : TypedTerm cData17148 cData4 :=
  (.add cData23533 cData23538)

def cData23540 : TypedTerm cData17148 cData4 :=
  (.mul cData23449 cData23521)

def cData23541 : TypedTerm cData17148 cData4 :=
  (.mul cData23451 cData23445)

def cData23542 : TypedTerm cData17148 cData4 :=
  (.neg cData23541)

def cData23543 : TypedTerm cData17148 cData4 :=
  (.add cData23540 cData23542)

def cData23544 : TypedTerm cData17148 cData4 :=
  (.mul cData23543 cData23444)

def cData23545 : TypedTerm cData17148 cData4 :=
  (.add cData23530 cData23531)

def cData23546 : TypedTerm cData17148 cData4 :=
  (.mul cData23545 cData23449)

def cData23547 : TypedTerm cData17148 cData4 :=
  (.add cData23544 cData23546)

def cData23548 : TypedTerm cData17148 cData5 :=
  (.pair cData23539 cData23547)

def cData23549 : TypedFormula cData17148 :=
  (.eq cData23520 cData23548)

def cData23550 : TypedTerm cData23309 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData23551 : TypedTerm cData23309 cData11 :=
  (.snd cData23550)

def cData23552 : TypedTerm cData23309 cData10 :=
  (.snd cData23551)

def cData23553 : TypedTerm cData23309 cData9 :=
  (.snd cData23552)

def cData23554 : TypedTerm cData23309 cData6 :=
  (.app cData23553 cData23314)

def cData23555 : TypedTerm cData23318 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData23556 : TypedTerm cData23318 cData4 :=
  (.ite cData23555 cData23336 cData23341)

def cData23557 : TypedTerm cData23318 cData4 :=
  (.mul cData23320 cData23556)

def cData23558 : TypedTerm cData23316 cData4 :=
  (.sum cData23317 cData23557)

def cData23559 : TypedTerm cData23309 cData6 :=
  (.lam cData23558)

def cData23560 : TypedFormula cData23309 :=
  (.eq cData23554 cData23559)

def cData23561 : TypedTerm cData23309 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData23562 : TypedTerm cData23309 cData12 :=
  (.snd cData23561)

def cData23563 : TypedTerm cData23309 cData11 :=
  (.snd cData23562)

def cData23564 : TypedTerm cData23309 cData10 :=
  (.snd cData23563)

def cData23565 : TypedTerm cData23309 cData9 :=
  (.snd cData23564)

def cData23566 : TypedTerm cData23309 cData6 :=
  (.app cData23565 cData23314)

def cData23567 : TypedTerm cData23318 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData23568 : TypedTerm cData23318 cData11 :=
  (.snd cData23567)

def cData23569 : TypedTerm cData23318 cData10 :=
  (.snd cData23568)

def cData23570 : TypedTerm cData23318 cData5 :=
  (.fst cData23569)

def cData23571 : TypedTerm cData23318 cData4 :=
  (.fst cData23570)

def cData23572 : TypedTerm cData23318 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData23573 : TypedTerm cData23318 cData4 :=
  (.fst cData23572)

def cData23574 : TypedTerm cData23318 cData4 :=
  (.star cData23573)

def cData23575 : TypedTerm cData23318 cData4 :=
  (.mul cData23571 cData23574)

def cData23576 : TypedTerm cData23318 cData4 :=
  (.star cData23571)

def cData23577 : TypedTerm cData23318 cData4 :=
  (.mul cData23573 cData23576)

def cData23578 : TypedTerm cData23318 cData4 :=
  (.neg cData23577)

def cData23579 : TypedTerm cData23318 cData4 :=
  (.add cData23575 cData23578)

def cData23580 : TypedTerm cData23318 cData4 :=
  (.snd cData23570)

def cData23581 : TypedTerm cData23318 cData4 :=
  (.snd cData23572)

def cData23582 : TypedTerm cData23318 cData4 :=
  (.star cData23581)

def cData23583 : TypedTerm cData23318 cData4 :=
  (.mul cData23580 cData23582)

def cData23584 : TypedTerm cData23318 cData4 :=
  (.star cData23580)

def cData23585 : TypedTerm cData23318 cData4 :=
  (.mul cData23581 cData23584)

def cData23586 : TypedTerm cData23318 cData4 :=
  (.neg cData23585)

def cData23587 : TypedTerm cData23318 cData4 :=
  (.add cData23583 cData23586)

def cData23588 : TypedTerm cData23318 cData4 :=
  (.add cData23579 cData23587)

def cData23589 : TypedTerm cData23318 cData4 :=
  (.add cData23579 cData23588)

def cData23590 : TypedTerm cData23318 cData4 :=
  (.mul cData23589 cData23326)

def cData23591 : TypedTerm cData23318 cData4 :=
  (.mul cData23571 cData23582)

def cData23592 : TypedTerm cData23318 cData4 :=
  (.mul cData23573 cData23584)

def cData23593 : TypedTerm cData23318 cData4 :=
  (.neg cData23592)

def cData23594 : TypedTerm cData23318 cData4 :=
  (.add cData23591 cData23593)

def cData23595 : TypedTerm cData23318 cData4 :=
  (.mul cData23594 cData23330)

def cData23596 : TypedTerm cData23318 cData4 :=
  (.add cData23590 cData23595)

def cData23597 : TypedTerm cData23318 cData4 :=
  (.mul cData23580 cData23574)

def cData23598 : TypedTerm cData23318 cData4 :=
  (.mul cData23581 cData23576)

def cData23599 : TypedTerm cData23318 cData4 :=
  (.neg cData23598)

def cData23600 : TypedTerm cData23318 cData4 :=
  (.add cData23597 cData23599)

def cData23601 : TypedTerm cData23318 cData4 :=
  (.mul cData23600 cData23326)

def cData23602 : TypedTerm cData23318 cData4 :=
  (.add cData23587 cData23588)

def cData23603 : TypedTerm cData23318 cData4 :=
  (.mul cData23602 cData23330)

def cData23604 : TypedTerm cData23318 cData4 :=
  (.add cData23601 cData23603)

def cData23605 : TypedTerm cData23318 cData5 :=
  (.pair cData23596 cData23604)

def cData23606 : TypedTerm cData23318 cData4 :=
  (.fst cData23605)

def cData23607 : TypedTerm cData23318 cData4 :=
  (.star cData23606)

def cData23608 : TypedTerm cData23318 cData4 :=
  (.mul cData23324 cData23607)

def cData23609 : TypedTerm cData23318 cData4 :=
  (.snd cData23605)

def cData23610 : TypedTerm cData23318 cData4 :=
  (.star cData23609)

def cData23611 : TypedTerm cData23318 cData4 :=
  (.mul cData23329 cData23610)

def cData23612 : TypedTerm cData23318 cData4 :=
  (.add cData23608 cData23611)

def cData23613 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23612)

def cData23614 : TypedTerm cData23318 cData4 :=
  (.mul cData23613 cData23613)

def cData23615 : TypedTerm cData23318 cData4 :=
  (.mul cData23614 cData23613)

def cData23616 : TypedTerm cData23318 cData4 :=
  (.neg cData23612)

def cData23617 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23616)

def cData23618 : TypedTerm cData23318 cData4 :=
  (.mul cData23617 cData23617)

def cData23619 : TypedTerm cData23318 cData4 :=
  (.mul cData23618 cData23617)

def cData23620 : TypedTerm cData23318 cData4 :=
  (.inv cData23619)

def cData23621 : TypedTerm cData23318 cData4 :=
  (.ite cData23555 cData23615 cData23620)

def cData23622 : TypedTerm cData23318 cData4 :=
  (.mul cData23320 cData23621)

def cData23623 : TypedTerm cData23316 cData4 :=
  (.sum cData23317 cData23622)

def cData23624 : TypedTerm cData23309 cData6 :=
  (.lam cData23623)

def cData23625 : TypedFormula cData23309 :=
  (.eq cData23566 cData23624)

def cData23626 : TypedFormula cData23309 :=
  (.imp cData23560 cData23625)

def cData23627 : TypedFormula cData23308 :=
  (.all cData16 cData23626)

def cData23628 : TypedFormula cData17148 :=
  (.all cData8 cData23627)

def cData23629 : TypedFormula cData17148 :=
  (.conj cData23549 cData23628)

def cData23630 : TypedFormula cData17148 :=
  (.conj cData23519 cData23629)

def cData23631 : TypedFormula cData17148 :=
  (.conj cData23517 cData23630)

def cData23632 : TypedFormula cData17148 :=
  (.conj cData23515 cData23631)

def cData23633 : TypedFormula cData17148 :=
  (.conj cData23462 cData23632)

def cData23634 : TypedTerm cData17148 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData23635 : TypedTerm cData17148 cData4 :=
  (.fst cData23634)

def cData23636 : TypedTerm cData17148 cData4 :=
  (.mul cData23445 cData23635)

def cData23637 : TypedTerm cData17148 cData4 :=
  (.snd cData23634)

def cData23638 : TypedTerm cData17148 cData4 :=
  (.mul cData23450 cData23637)

def cData23639 : TypedTerm cData17148 cData4 :=
  (.add cData23636 cData23638)

def cData23640 : TypedFormula cData17148 :=
  (.eq cData23639 cData23454)

def cData23641 : TypedTerm cData17148 cData4 :=
  (.mul cData23444 cData23637)

def cData23642 : TypedTerm cData17148 cData4 :=
  (.mul cData23449 cData23635)

def cData23643 : TypedTerm cData17148 cData4 :=
  (.neg cData23642)

def cData23644 : TypedTerm cData17148 cData4 :=
  (.add cData23641 cData23643)

def cData23645 : TypedFormula cData17148 :=
  (.eq cData23644 cData23460)

def cData23646 : TypedFormula cData17148 :=
  (.conj cData23640 cData23645)

def cData23647 : TypedTerm cData17148 cData7 :=
  (.fst cData21364)

def cData23648 : TypedTerm cData23206 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData23649 : TypedTerm cData23206 cData4 :=
  (.fst cData23648)

def cData23650 : TypedTerm cData23206 cData4 :=
  (.star cData23649)

def cData23651 : TypedTerm cData23206 cData4 :=
  (.mul cData23469 cData23650)

def cData23652 : TypedTerm cData23206 cData4 :=
  (.mul cData23649 cData23474)

def cData23653 : TypedTerm cData23206 cData4 :=
  (.neg cData23652)

def cData23654 : TypedTerm cData23206 cData4 :=
  (.add cData23651 cData23653)

def cData23655 : TypedTerm cData23206 cData4 :=
  (.snd cData23648)

def cData23656 : TypedTerm cData23206 cData4 :=
  (.star cData23655)

def cData23657 : TypedTerm cData23206 cData4 :=
  (.mul cData23478 cData23656)

def cData23658 : TypedTerm cData23206 cData4 :=
  (.mul cData23655 cData23482)

def cData23659 : TypedTerm cData23206 cData4 :=
  (.neg cData23658)

def cData23660 : TypedTerm cData23206 cData4 :=
  (.add cData23657 cData23659)

def cData23661 : TypedTerm cData23206 cData4 :=
  (.add cData23654 cData23660)

def cData23662 : TypedTerm cData23206 cData4 :=
  (.add cData23654 cData23661)

def cData23663 : TypedTerm cData23206 cData4 :=
  (.mul cData23662 cData23232)

def cData23664 : TypedTerm cData23206 cData4 :=
  (.mul cData23469 cData23656)

def cData23665 : TypedTerm cData23206 cData4 :=
  (.mul cData23649 cData23482)

def cData23666 : TypedTerm cData23206 cData4 :=
  (.neg cData23665)

def cData23667 : TypedTerm cData23206 cData4 :=
  (.add cData23664 cData23666)

def cData23668 : TypedTerm cData23206 cData4 :=
  (.mul cData23667 cData23238)

def cData23669 : TypedTerm cData23206 cData4 :=
  (.add cData23663 cData23668)

def cData23670 : TypedTerm cData23206 cData4 :=
  (.mul cData23478 cData23650)

def cData23671 : TypedTerm cData23206 cData4 :=
  (.mul cData23655 cData23474)

def cData23672 : TypedTerm cData23206 cData4 :=
  (.neg cData23671)

def cData23673 : TypedTerm cData23206 cData4 :=
  (.add cData23670 cData23672)

def cData23674 : TypedTerm cData23206 cData4 :=
  (.mul cData23673 cData23232)

def cData23675 : TypedTerm cData23206 cData4 :=
  (.add cData23660 cData23661)

def cData23676 : TypedTerm cData23206 cData4 :=
  (.mul cData23675 cData23238)

def cData23677 : TypedTerm cData23206 cData4 :=
  (.add cData23674 cData23676)

def cData23678 : TypedTerm cData23206 cData5 :=
  (.pair cData23669 cData23677)

def cData23679 : TypedTerm cData23206 cData6 :=
  (.app cData23465 cData23678)

def cData23680 : TypedTerm cData23206 cData4 :=
  (.mul cData23662 cData23252)

def cData23681 : TypedTerm cData23206 cData4 :=
  (.mul cData23667 cData23254)

def cData23682 : TypedTerm cData23206 cData4 :=
  (.add cData23680 cData23681)

def cData23683 : TypedTerm cData23206 cData4 :=
  (.mul cData23673 cData23252)

def cData23684 : TypedTerm cData23206 cData4 :=
  (.mul cData23675 cData23254)

def cData23685 : TypedTerm cData23206 cData4 :=
  (.add cData23683 cData23684)

def cData23686 : TypedTerm cData23206 cData5 :=
  (.pair cData23682 cData23685)

def cData23687 : TypedTerm cData23206 cData4 :=
  (.app cData23679 cData23686)

def cData23688 : TypedTerm cData17155 cData6 :=
  (.lam cData23687)

def cData23689 : TypedTerm cData17148 cData7 :=
  (.lam cData23688)

def cData23690 : TypedFormula cData17148 :=
  (.eq cData23647 cData23689)

def cData23691 : TypedTerm cData17148 cData7 :=
  (.fst cData21365)

def cData23692 : TypedFormula cData17148 :=
  (.eq cData23691 cData23647)

def cData23693 : TypedTerm cData17148 cData4 :=
  (.fst cData21366)

def cData23694 : TypedFormula cData17148 :=
  (.eq cData23693 cData23460)

def cData23695 : TypedTerm cData17148 cData5 :=
  (.fst cData21367)

def cData23696 : TypedTerm cData17148 cData4 :=
  (.star cData23635)

def cData23697 : TypedTerm cData17148 cData4 :=
  (.mul cData23444 cData23696)

def cData23698 : TypedTerm cData17148 cData4 :=
  (.mul cData23635 cData23445)

def cData23699 : TypedTerm cData17148 cData4 :=
  (.neg cData23698)

def cData23700 : TypedTerm cData17148 cData4 :=
  (.add cData23697 cData23699)

def cData23701 : TypedTerm cData17148 cData4 :=
  (.star cData23637)

def cData23702 : TypedTerm cData17148 cData4 :=
  (.mul cData23449 cData23701)

def cData23703 : TypedTerm cData17148 cData4 :=
  (.mul cData23637 cData23450)

def cData23704 : TypedTerm cData17148 cData4 :=
  (.neg cData23703)

def cData23705 : TypedTerm cData17148 cData4 :=
  (.add cData23702 cData23704)

def cData23706 : TypedTerm cData17148 cData4 :=
  (.add cData23700 cData23705)

def cData23707 : TypedTerm cData17148 cData4 :=
  (.add cData23700 cData23706)

def cData23708 : TypedTerm cData17148 cData4 :=
  (.mul cData23707 cData23444)

def cData23709 : TypedTerm cData17148 cData4 :=
  (.mul cData23444 cData23701)

def cData23710 : TypedTerm cData17148 cData4 :=
  (.mul cData23635 cData23450)

def cData23711 : TypedTerm cData17148 cData4 :=
  (.neg cData23710)

def cData23712 : TypedTerm cData17148 cData4 :=
  (.add cData23709 cData23711)

def cData23713 : TypedTerm cData17148 cData4 :=
  (.mul cData23712 cData23449)

def cData23714 : TypedTerm cData17148 cData4 :=
  (.add cData23708 cData23713)

def cData23715 : TypedTerm cData17148 cData4 :=
  (.mul cData23449 cData23696)

def cData23716 : TypedTerm cData17148 cData4 :=
  (.mul cData23637 cData23445)

def cData23717 : TypedTerm cData17148 cData4 :=
  (.neg cData23716)

def cData23718 : TypedTerm cData17148 cData4 :=
  (.add cData23715 cData23717)

def cData23719 : TypedTerm cData17148 cData4 :=
  (.mul cData23718 cData23444)

def cData23720 : TypedTerm cData17148 cData4 :=
  (.add cData23705 cData23706)

def cData23721 : TypedTerm cData17148 cData4 :=
  (.mul cData23720 cData23449)

def cData23722 : TypedTerm cData17148 cData4 :=
  (.add cData23719 cData23721)

def cData23723 : TypedTerm cData17148 cData5 :=
  (.pair cData23714 cData23722)

def cData23724 : TypedFormula cData17148 :=
  (.eq cData23695 cData23723)

def cData23725 : TypedTerm cData23309 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData23726 : TypedTerm cData23309 cData12 :=
  (.snd cData23725)

def cData23727 : TypedTerm cData23309 cData11 :=
  (.snd cData23726)

def cData23728 : TypedTerm cData23309 cData10 :=
  (.snd cData23727)

def cData23729 : TypedTerm cData23309 cData9 :=
  (.snd cData23728)

def cData23730 : TypedTerm cData23309 cData6 :=
  (.app cData23729 cData23314)

def cData23731 : TypedTerm cData23318 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData23732 : TypedTerm cData23318 cData4 :=
  (.fst cData23731)

def cData23733 : TypedTerm cData23318 cData4 :=
  (.star cData23732)

def cData23734 : TypedTerm cData23318 cData4 :=
  (.mul cData23571 cData23733)

def cData23735 : TypedTerm cData23318 cData4 :=
  (.mul cData23732 cData23576)

def cData23736 : TypedTerm cData23318 cData4 :=
  (.neg cData23735)

def cData23737 : TypedTerm cData23318 cData4 :=
  (.add cData23734 cData23736)

def cData23738 : TypedTerm cData23318 cData4 :=
  (.snd cData23731)

def cData23739 : TypedTerm cData23318 cData4 :=
  (.star cData23738)

def cData23740 : TypedTerm cData23318 cData4 :=
  (.mul cData23580 cData23739)

def cData23741 : TypedTerm cData23318 cData4 :=
  (.mul cData23738 cData23584)

def cData23742 : TypedTerm cData23318 cData4 :=
  (.neg cData23741)

def cData23743 : TypedTerm cData23318 cData4 :=
  (.add cData23740 cData23742)

def cData23744 : TypedTerm cData23318 cData4 :=
  (.add cData23737 cData23743)

def cData23745 : TypedTerm cData23318 cData4 :=
  (.add cData23737 cData23744)

def cData23746 : TypedTerm cData23318 cData4 :=
  (.mul cData23745 cData23326)

def cData23747 : TypedTerm cData23318 cData4 :=
  (.mul cData23571 cData23739)

def cData23748 : TypedTerm cData23318 cData4 :=
  (.mul cData23732 cData23584)

def cData23749 : TypedTerm cData23318 cData4 :=
  (.neg cData23748)

def cData23750 : TypedTerm cData23318 cData4 :=
  (.add cData23747 cData23749)

def cData23751 : TypedTerm cData23318 cData4 :=
  (.mul cData23750 cData23330)

def cData23752 : TypedTerm cData23318 cData4 :=
  (.add cData23746 cData23751)

def cData23753 : TypedTerm cData23318 cData4 :=
  (.mul cData23580 cData23733)

def cData23754 : TypedTerm cData23318 cData4 :=
  (.mul cData23738 cData23576)

def cData23755 : TypedTerm cData23318 cData4 :=
  (.neg cData23754)

def cData23756 : TypedTerm cData23318 cData4 :=
  (.add cData23753 cData23755)

def cData23757 : TypedTerm cData23318 cData4 :=
  (.mul cData23756 cData23326)

def cData23758 : TypedTerm cData23318 cData4 :=
  (.add cData23743 cData23744)

def cData23759 : TypedTerm cData23318 cData4 :=
  (.mul cData23758 cData23330)

def cData23760 : TypedTerm cData23318 cData4 :=
  (.add cData23757 cData23759)

def cData23761 : TypedTerm cData23318 cData5 :=
  (.pair cData23752 cData23760)

def cData23762 : TypedTerm cData23318 cData4 :=
  (.fst cData23761)

def cData23763 : TypedTerm cData23318 cData4 :=
  (.star cData23762)

def cData23764 : TypedTerm cData23318 cData4 :=
  (.mul cData23324 cData23763)

def cData23765 : TypedTerm cData23318 cData4 :=
  (.snd cData23761)

def cData23766 : TypedTerm cData23318 cData4 :=
  (.star cData23765)

def cData23767 : TypedTerm cData23318 cData4 :=
  (.mul cData23329 cData23766)

def cData23768 : TypedTerm cData23318 cData4 :=
  (.add cData23764 cData23767)

def cData23769 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23768)

def cData23770 : TypedTerm cData23318 cData4 :=
  (.mul cData23769 cData23769)

def cData23771 : TypedTerm cData23318 cData4 :=
  (.mul cData23770 cData23769)

def cData23772 : TypedTerm cData23318 cData4 :=
  (.neg cData23768)

def cData23773 : TypedTerm cData23318 cData4 :=
  (.add cData23322 cData23772)

def cData23774 : TypedTerm cData23318 cData4 :=
  (.mul cData23773 cData23773)

def cData23775 : TypedTerm cData23318 cData4 :=
  (.mul cData23774 cData23773)

def cData23776 : TypedTerm cData23318 cData4 :=
  (.inv cData23775)

def cData23777 : TypedTerm cData23318 cData4 :=
  (.ite cData23555 cData23771 cData23776)

def cData23778 : TypedTerm cData23318 cData4 :=
  (.mul cData23320 cData23777)

def cData23779 : TypedTerm cData23316 cData4 :=
  (.sum cData23317 cData23778)

def cData23780 : TypedTerm cData23309 cData6 :=
  (.lam cData23779)

def cData23781 : TypedFormula cData23309 :=
  (.eq cData23730 cData23780)

def cData23782 : TypedFormula cData23309 :=
  (.imp cData23560 cData23781)

def cData23783 : TypedFormula cData23308 :=
  (.all cData16 cData23782)

def cData23784 : TypedFormula cData17148 :=
  (.all cData8 cData23783)

def cData23785 : TypedFormula cData17148 :=
  (.conj cData23724 cData23784)

def cData23786 : TypedFormula cData17148 :=
  (.conj cData23694 cData23785)

def cData23787 : TypedFormula cData17148 :=
  (.conj cData23692 cData23786)

def cData23788 : TypedFormula cData17148 :=
  (.conj cData23690 cData23787)

def cData23789 : TypedFormula cData17148 :=
  (.conj cData23646 cData23788)

def cData23790 : TypedFormula cData23309 :=
  (.eq cData23566 cData23559)

def cData23791 : TypedFormula cData23308 :=
  (.ex cData16 cData23790)

def cData23792 : TypedFormula cData17148 :=
  (.all cData8 cData23791)

def cData23793 : TypedTerm cData17148 cData7 :=
  (.fst cData21185)

def cData23794 : TypedTerm cData23206 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData23795 : TypedTerm cData23206 cData4 :=
  .one

def cData23796 : TypedTerm cData23206 cData4 :=
  (.star cData23252)

def cData23797 : TypedTerm cData23206 cData4 :=
  (.mul cData23232 cData23796)

def cData23798 : TypedTerm cData23206 cData4 :=
  (.star cData23254)

def cData23799 : TypedTerm cData23206 cData4 :=
  (.mul cData23238 cData23798)

def cData23800 : TypedTerm cData23206 cData4 :=
  (.add cData23797 cData23799)

def cData23801 : TypedTerm cData23206 cData4 :=
  (.add cData23795 cData23800)

def cData23802 : TypedTerm cData23206 cData4 :=
  (.mul cData23801 cData23801)

def cData23803 : TypedTerm cData23206 cData4 :=
  (.mul cData23802 cData23801)

def cData23804 : TypedTerm cData23206 cData4 :=
  (.neg cData23800)

def cData23805 : TypedTerm cData23206 cData4 :=
  (.add cData23795 cData23804)

def cData23806 : TypedTerm cData23206 cData4 :=
  (.mul cData23805 cData23805)

def cData23807 : TypedTerm cData23206 cData4 :=
  (.mul cData23806 cData23805)

def cData23808 : TypedTerm cData23206 cData4 :=
  (.inv cData23807)

def cData23809 : TypedTerm cData23206 cData4 :=
  (.ite cData23794 cData23803 cData23808)

def cData23810 : TypedTerm cData17155 cData6 :=
  (.lam cData23809)

def cData23811 : TypedTerm cData17148 cData7 :=
  (.lam cData23810)

def cData23812 : TypedFormula cData17148 :=
  (.eq cData23793 cData23811)

def cData23813 : TypedTerm cData17148 cData4 :=
  (.star cData23460)

def cData23814 : TypedTerm cData17148 cData4 :=
  (.mul cData23813 cData23460)

def cData23815 : TypedTerm cData17148 cData4 :=
  .one

def cData23816 : TypedFormula cData17148 :=
  (.eq cData23814 cData23815)

def cData23817 : TypedTerm cData17148 cData4 :=
  (.mul cData23445 cData23444)

def cData23818 : TypedTerm cData17148 cData4 :=
  (.mul cData23450 cData23449)

def cData23819 : TypedTerm cData17148 cData4 :=
  (.add cData23817 cData23818)

def cData23820 : TypedFormula cData17148 :=
  (.eq cData23819 cData23815)

def cData23821 : TypedFormula cData17148 :=
  (.conj cData23816 cData23820)

def cData23822 : TypedFormula cData17148 :=
  (.conj cData23812 cData23821)

def cData23823 : TypedTerm cData17155 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData23824 : TypedTerm cData17155 cData11 :=
  (.snd cData23823)

def cData23825 : TypedTerm cData17155 cData10 :=
  (.snd cData23824)

def cData23826 : TypedTerm cData17155 cData5 :=
  (.fst cData23825)

def cData23827 : TypedTerm cData17155 cData4 :=
  (.fst cData23826)

def cData23828 : TypedTerm cData17155 cData4 :=
  (.star cData23827)

def cData23829 : TypedTerm cData17155 cData5 :=
  (.bound .zero)

def cData23830 : TypedTerm cData17155 cData4 :=
  (.fst cData23829)

def cData23831 : TypedTerm cData17155 cData4 :=
  (.mul cData23828 cData23830)

def cData23832 : TypedTerm cData17155 cData4 :=
  (.snd cData23826)

def cData23833 : TypedTerm cData17155 cData4 :=
  (.star cData23832)

def cData23834 : TypedTerm cData17155 cData4 :=
  (.snd cData23829)

def cData23835 : TypedTerm cData17155 cData4 :=
  (.mul cData23833 cData23834)

def cData23836 : TypedTerm cData17155 cData4 :=
  (.add cData23831 cData23835)

def cData23837 : TypedTerm cData17155 cData4 :=
  .zero

def cData23838 : TypedFormula cData17155 :=
  (.eq cData23836 cData23837)

def cData23839 : TypedTerm cData17155 cData4 :=
  (.mul cData23827 cData23834)

def cData23840 : TypedTerm cData17155 cData4 :=
  (.mul cData23832 cData23830)

def cData23841 : TypedTerm cData17155 cData4 :=
  (.neg cData23840)

def cData23842 : TypedTerm cData17155 cData4 :=
  (.add cData23839 cData23841)

def cData23843 : TypedTerm cData17155 cData4 :=
  (.fst cData23824)

def cData23844 : TypedFormula cData17155 :=
  (.eq cData23842 cData23843)

def cData23845 : TypedFormula cData17155 :=
  (.conj cData23838 cData23844)

def cData23846 : TypedTerm cData17155 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData23847 : TypedTerm cData17155 cData7 :=
  (.fst cData23846)

def cData23848 : List Ty :=
  [cData5, cData5, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23849 : TypedTerm cData23848 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData23850 : TypedTerm cData23848 cData7 :=
  (.fst cData23849)

def cData23851 : TypedTerm cData23848 cData11 :=
  (.snd cData23849)

def cData23852 : TypedTerm cData23848 cData10 :=
  (.snd cData23851)

def cData23853 : TypedTerm cData23848 cData5 :=
  (.fst cData23852)

def cData23854 : TypedTerm cData23848 cData4 :=
  (.fst cData23853)

def cData23855 : TypedTerm cData23848 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData23856 : TypedTerm cData23848 cData4 :=
  (.fst cData23855)

def cData23857 : TypedTerm cData23848 cData4 :=
  (.star cData23856)

def cData23858 : TypedTerm cData23848 cData4 :=
  (.mul cData23854 cData23857)

def cData23859 : TypedTerm cData23848 cData4 :=
  (.star cData23854)

def cData23860 : TypedTerm cData23848 cData4 :=
  (.mul cData23856 cData23859)

def cData23861 : TypedTerm cData23848 cData4 :=
  (.neg cData23860)

def cData23862 : TypedTerm cData23848 cData4 :=
  (.add cData23858 cData23861)

def cData23863 : TypedTerm cData23848 cData4 :=
  (.snd cData23853)

def cData23864 : TypedTerm cData23848 cData4 :=
  (.snd cData23855)

def cData23865 : TypedTerm cData23848 cData4 :=
  (.star cData23864)

def cData23866 : TypedTerm cData23848 cData4 :=
  (.mul cData23863 cData23865)

def cData23867 : TypedTerm cData23848 cData4 :=
  (.star cData23863)

def cData23868 : TypedTerm cData23848 cData4 :=
  (.mul cData23864 cData23867)

def cData23869 : TypedTerm cData23848 cData4 :=
  (.neg cData23868)

def cData23870 : TypedTerm cData23848 cData4 :=
  (.add cData23866 cData23869)

def cData23871 : TypedTerm cData23848 cData4 :=
  (.add cData23862 cData23870)

def cData23872 : TypedTerm cData23848 cData4 :=
  (.add cData23862 cData23871)

def cData23873 : TypedTerm cData23848 cData5 :=
  (.bound (.succ .zero))

def cData23874 : TypedTerm cData23848 cData4 :=
  (.fst cData23873)

def cData23875 : TypedTerm cData23848 cData4 :=
  (.mul cData23872 cData23874)

def cData23876 : TypedTerm cData23848 cData4 :=
  (.mul cData23854 cData23865)

def cData23877 : TypedTerm cData23848 cData4 :=
  (.mul cData23856 cData23867)

def cData23878 : TypedTerm cData23848 cData4 :=
  (.neg cData23877)

def cData23879 : TypedTerm cData23848 cData4 :=
  (.add cData23876 cData23878)

def cData23880 : TypedTerm cData23848 cData4 :=
  (.snd cData23873)

def cData23881 : TypedTerm cData23848 cData4 :=
  (.mul cData23879 cData23880)

def cData23882 : TypedTerm cData23848 cData4 :=
  (.add cData23875 cData23881)

def cData23883 : TypedTerm cData23848 cData4 :=
  (.mul cData23863 cData23857)

def cData23884 : TypedTerm cData23848 cData4 :=
  (.mul cData23864 cData23859)

def cData23885 : TypedTerm cData23848 cData4 :=
  (.neg cData23884)

def cData23886 : TypedTerm cData23848 cData4 :=
  (.add cData23883 cData23885)

def cData23887 : TypedTerm cData23848 cData4 :=
  (.mul cData23886 cData23874)

def cData23888 : TypedTerm cData23848 cData4 :=
  (.add cData23870 cData23871)

def cData23889 : TypedTerm cData23848 cData4 :=
  (.mul cData23888 cData23880)

def cData23890 : TypedTerm cData23848 cData4 :=
  (.add cData23887 cData23889)

def cData23891 : TypedTerm cData23848 cData5 :=
  (.pair cData23882 cData23890)

def cData23892 : TypedTerm cData23848 cData6 :=
  (.app cData23850 cData23891)

def cData23893 : TypedTerm cData23848 cData5 :=
  (.bound .zero)

def cData23894 : TypedTerm cData23848 cData4 :=
  (.fst cData23893)

def cData23895 : TypedTerm cData23848 cData4 :=
  (.mul cData23872 cData23894)

def cData23896 : TypedTerm cData23848 cData4 :=
  (.snd cData23893)

def cData23897 : TypedTerm cData23848 cData4 :=
  (.mul cData23879 cData23896)

def cData23898 : TypedTerm cData23848 cData4 :=
  (.add cData23895 cData23897)

def cData23899 : TypedTerm cData23848 cData4 :=
  (.mul cData23886 cData23894)

def cData23900 : TypedTerm cData23848 cData4 :=
  (.mul cData23888 cData23896)

def cData23901 : TypedTerm cData23848 cData4 :=
  (.add cData23899 cData23900)

def cData23902 : TypedTerm cData23848 cData5 :=
  (.pair cData23898 cData23901)

def cData23903 : TypedTerm cData23848 cData4 :=
  (.app cData23892 cData23902)

def cData23904 : TypedTerm cData23206 cData6 :=
  (.lam cData23903)

def cData23905 : TypedTerm cData17155 cData7 :=
  (.lam cData23904)

def cData23906 : TypedFormula cData17155 :=
  (.eq cData23847 cData23905)

def cData23907 : TypedTerm cData17155 cData12 :=
  (.snd cData23846)

def cData23908 : TypedTerm cData17155 cData7 :=
  (.fst cData23907)

def cData23909 : TypedFormula cData17155 :=
  (.eq cData23908 cData23847)

def cData23910 : TypedTerm cData17155 cData11 :=
  (.snd cData23907)

def cData23911 : TypedTerm cData17155 cData4 :=
  (.fst cData23910)

def cData23912 : TypedFormula cData17155 :=
  (.eq cData23911 cData23843)

def cData23913 : TypedTerm cData17155 cData10 :=
  (.snd cData23910)

def cData23914 : TypedTerm cData17155 cData5 :=
  (.fst cData23913)

def cData23915 : TypedTerm cData17155 cData4 :=
  (.star cData23830)

def cData23916 : TypedTerm cData17155 cData4 :=
  (.mul cData23827 cData23915)

def cData23917 : TypedTerm cData17155 cData4 :=
  (.mul cData23830 cData23828)

def cData23918 : TypedTerm cData17155 cData4 :=
  (.neg cData23917)

def cData23919 : TypedTerm cData17155 cData4 :=
  (.add cData23916 cData23918)

def cData23920 : TypedTerm cData17155 cData4 :=
  (.star cData23834)

def cData23921 : TypedTerm cData17155 cData4 :=
  (.mul cData23832 cData23920)

def cData23922 : TypedTerm cData17155 cData4 :=
  (.mul cData23834 cData23833)

def cData23923 : TypedTerm cData17155 cData4 :=
  (.neg cData23922)

def cData23924 : TypedTerm cData17155 cData4 :=
  (.add cData23921 cData23923)

def cData23925 : TypedTerm cData17155 cData4 :=
  (.add cData23919 cData23924)

def cData23926 : TypedTerm cData17155 cData4 :=
  (.add cData23919 cData23925)

def cData23927 : TypedTerm cData17155 cData4 :=
  (.mul cData23926 cData23827)

def cData23928 : TypedTerm cData17155 cData4 :=
  (.mul cData23827 cData23920)

def cData23929 : TypedTerm cData17155 cData4 :=
  (.mul cData23830 cData23833)

def cData23930 : TypedTerm cData17155 cData4 :=
  (.neg cData23929)

def cData23931 : TypedTerm cData17155 cData4 :=
  (.add cData23928 cData23930)

def cData23932 : TypedTerm cData17155 cData4 :=
  (.mul cData23931 cData23832)

def cData23933 : TypedTerm cData17155 cData4 :=
  (.add cData23927 cData23932)

def cData23934 : TypedTerm cData17155 cData4 :=
  (.mul cData23832 cData23915)

def cData23935 : TypedTerm cData17155 cData4 :=
  (.mul cData23834 cData23828)

def cData23936 : TypedTerm cData17155 cData4 :=
  (.neg cData23935)

def cData23937 : TypedTerm cData17155 cData4 :=
  (.add cData23934 cData23936)

def cData23938 : TypedTerm cData17155 cData4 :=
  (.mul cData23937 cData23827)

def cData23939 : TypedTerm cData17155 cData4 :=
  (.add cData23924 cData23925)

def cData23940 : TypedTerm cData17155 cData4 :=
  (.mul cData23939 cData23832)

def cData23941 : TypedTerm cData17155 cData4 :=
  (.add cData23938 cData23940)

def cData23942 : TypedTerm cData17155 cData5 :=
  (.pair cData23933 cData23941)

def cData23943 : TypedFormula cData17155 :=
  (.eq cData23914 cData23942)

def cData23944 : List Ty :=
  [cData8, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23945 : List Ty :=
  [cData16, cData8, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23946 : TypedTerm cData23945 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData23947 : TypedTerm cData23945 cData11 :=
  (.snd cData23946)

def cData23948 : TypedTerm cData23945 cData10 :=
  (.snd cData23947)

def cData23949 : TypedTerm cData23945 cData9 :=
  (.snd cData23948)

def cData23950 : TypedTerm cData23945 cData8 :=
  (.bound (.succ .zero))

def cData23951 : TypedTerm cData23945 cData6 :=
  (.app cData23949 cData23950)

def cData23952 : List Ty :=
  [cData5, cData16, cData8, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23953 : TypedTerm cData23952 cData16 :=
  (.bound (.succ .zero))

def cData23954 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData23955 : TypedTerm cData23954 cData15 :=
  (.bound .zero)

def cData23956 : TypedTerm cData23954 cData4 :=
  (.fst cData23955)

def cData23957 : TypedTerm cData23954 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData23958 : TypedTerm cData23954 cData4 :=
  .one

def cData23959 : TypedTerm cData23954 cData5 :=
  (.bound (.succ .zero))

def cData23960 : TypedTerm cData23954 cData4 :=
  (.fst cData23959)

def cData23961 : TypedTerm cData23954 cData5 :=
  (.snd cData23955)

def cData23962 : TypedTerm cData23954 cData4 :=
  (.fst cData23961)

def cData23963 : TypedTerm cData23954 cData4 :=
  (.star cData23962)

def cData23964 : TypedTerm cData23954 cData4 :=
  (.mul cData23960 cData23963)

def cData23965 : TypedTerm cData23954 cData4 :=
  (.snd cData23959)

def cData23966 : TypedTerm cData23954 cData4 :=
  (.snd cData23961)

def cData23967 : TypedTerm cData23954 cData4 :=
  (.star cData23966)

def cData23968 : TypedTerm cData23954 cData4 :=
  (.mul cData23965 cData23967)

def cData23969 : TypedTerm cData23954 cData4 :=
  (.add cData23964 cData23968)

def cData23970 : TypedTerm cData23954 cData4 :=
  (.add cData23958 cData23969)

def cData23971 : TypedTerm cData23954 cData4 :=
  (.mul cData23970 cData23970)

def cData23972 : TypedTerm cData23954 cData4 :=
  (.mul cData23971 cData23970)

def cData23973 : TypedTerm cData23954 cData4 :=
  (.neg cData23969)

def cData23974 : TypedTerm cData23954 cData4 :=
  (.add cData23958 cData23973)

def cData23975 : TypedTerm cData23954 cData4 :=
  (.mul cData23974 cData23974)

def cData23976 : TypedTerm cData23954 cData4 :=
  (.mul cData23975 cData23974)

def cData23977 : TypedTerm cData23954 cData4 :=
  (.inv cData23976)

def cData23978 : TypedTerm cData23954 cData4 :=
  (.ite cData23957 cData23972 cData23977)

def cData23979 : TypedTerm cData23954 cData4 :=
  (.mul cData23956 cData23978)

def cData23980 : TypedTerm cData23952 cData4 :=
  (.sum cData23953 cData23979)

def cData23981 : TypedTerm cData23945 cData6 :=
  (.lam cData23980)

def cData23982 : TypedFormula cData23945 :=
  (.eq cData23951 cData23981)

def cData23983 : TypedTerm cData23945 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData23984 : TypedTerm cData23945 cData12 :=
  (.snd cData23983)

def cData23985 : TypedTerm cData23945 cData11 :=
  (.snd cData23984)

def cData23986 : TypedTerm cData23945 cData10 :=
  (.snd cData23985)

def cData23987 : TypedTerm cData23945 cData9 :=
  (.snd cData23986)

def cData23988 : TypedTerm cData23945 cData6 :=
  (.app cData23987 cData23950)

def cData23989 : TypedTerm cData23954 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData23990 : TypedTerm cData23954 cData11 :=
  (.snd cData23989)

def cData23991 : TypedTerm cData23954 cData10 :=
  (.snd cData23990)

def cData23992 : TypedTerm cData23954 cData5 :=
  (.fst cData23991)

def cData23993 : TypedTerm cData23954 cData4 :=
  (.fst cData23992)

def cData23994 : TypedTerm cData23954 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData23995 : TypedTerm cData23954 cData4 :=
  (.fst cData23994)

def cData23996 : TypedTerm cData23954 cData4 :=
  (.star cData23995)

def cData23997 : TypedTerm cData23954 cData4 :=
  (.mul cData23993 cData23996)

def cData23998 : TypedTerm cData23954 cData4 :=
  (.star cData23993)

def cData23999 : TypedTerm cData23954 cData4 :=
  (.mul cData23995 cData23998)

def cData24000 : TypedTerm cData23954 cData4 :=
  (.neg cData23999)

def cData24001 : TypedTerm cData23954 cData4 :=
  (.add cData23997 cData24000)

def cData24002 : TypedTerm cData23954 cData4 :=
  (.snd cData23992)

def cData24003 : TypedTerm cData23954 cData4 :=
  (.snd cData23994)

def cData24004 : TypedTerm cData23954 cData4 :=
  (.star cData24003)

def cData24005 : TypedTerm cData23954 cData4 :=
  (.mul cData24002 cData24004)

def cData24006 : TypedTerm cData23954 cData4 :=
  (.star cData24002)

def cData24007 : TypedTerm cData23954 cData4 :=
  (.mul cData24003 cData24006)

def cData24008 : TypedTerm cData23954 cData4 :=
  (.neg cData24007)

def cData24009 : TypedTerm cData23954 cData4 :=
  (.add cData24005 cData24008)

def cData24010 : TypedTerm cData23954 cData4 :=
  (.add cData24001 cData24009)

def cData24011 : TypedTerm cData23954 cData4 :=
  (.add cData24001 cData24010)

def cData24012 : TypedTerm cData23954 cData4 :=
  (.mul cData24011 cData23962)

def cData24013 : TypedTerm cData23954 cData4 :=
  (.mul cData23993 cData24004)

def cData24014 : TypedTerm cData23954 cData4 :=
  (.mul cData23995 cData24006)

def cData24015 : TypedTerm cData23954 cData4 :=
  (.neg cData24014)

def cData24016 : TypedTerm cData23954 cData4 :=
  (.add cData24013 cData24015)

def cData24017 : TypedTerm cData23954 cData4 :=
  (.mul cData24016 cData23966)

def cData24018 : TypedTerm cData23954 cData4 :=
  (.add cData24012 cData24017)

def cData24019 : TypedTerm cData23954 cData4 :=
  (.mul cData24002 cData23996)

def cData24020 : TypedTerm cData23954 cData4 :=
  (.mul cData24003 cData23998)

def cData24021 : TypedTerm cData23954 cData4 :=
  (.neg cData24020)

def cData24022 : TypedTerm cData23954 cData4 :=
  (.add cData24019 cData24021)

def cData24023 : TypedTerm cData23954 cData4 :=
  (.mul cData24022 cData23962)

def cData24024 : TypedTerm cData23954 cData4 :=
  (.add cData24009 cData24010)

def cData24025 : TypedTerm cData23954 cData4 :=
  (.mul cData24024 cData23966)

def cData24026 : TypedTerm cData23954 cData4 :=
  (.add cData24023 cData24025)

def cData24027 : TypedTerm cData23954 cData5 :=
  (.pair cData24018 cData24026)

def cData24028 : TypedTerm cData23954 cData4 :=
  (.fst cData24027)

def cData24029 : TypedTerm cData23954 cData4 :=
  (.star cData24028)

def cData24030 : TypedTerm cData23954 cData4 :=
  (.mul cData23960 cData24029)

def cData24031 : TypedTerm cData23954 cData4 :=
  (.snd cData24027)

def cData24032 : TypedTerm cData23954 cData4 :=
  (.star cData24031)

def cData24033 : TypedTerm cData23954 cData4 :=
  (.mul cData23965 cData24032)

def cData24034 : TypedTerm cData23954 cData4 :=
  (.add cData24030 cData24033)

def cData24035 : TypedTerm cData23954 cData4 :=
  (.add cData23958 cData24034)

def cData24036 : TypedTerm cData23954 cData4 :=
  (.mul cData24035 cData24035)

def cData24037 : TypedTerm cData23954 cData4 :=
  (.mul cData24036 cData24035)

def cData24038 : TypedTerm cData23954 cData4 :=
  (.neg cData24034)

def cData24039 : TypedTerm cData23954 cData4 :=
  (.add cData23958 cData24038)

def cData24040 : TypedTerm cData23954 cData4 :=
  (.mul cData24039 cData24039)

def cData24041 : TypedTerm cData23954 cData4 :=
  (.mul cData24040 cData24039)

def cData24042 : TypedTerm cData23954 cData4 :=
  (.inv cData24041)

def cData24043 : TypedTerm cData23954 cData4 :=
  (.ite cData23957 cData24037 cData24042)

def cData24044 : TypedTerm cData23954 cData4 :=
  (.mul cData23956 cData24043)

def cData24045 : TypedTerm cData23952 cData4 :=
  (.sum cData23953 cData24044)

def cData24046 : TypedTerm cData23945 cData6 :=
  (.lam cData24045)

def cData24047 : TypedFormula cData23945 :=
  (.eq cData23988 cData24046)

def cData24048 : TypedFormula cData23945 :=
  (.imp cData23982 cData24047)

def cData24049 : TypedFormula cData23944 :=
  (.all cData16 cData24048)

def cData24050 : TypedFormula cData17155 :=
  (.all cData8 cData24049)

def cData24051 : TypedFormula cData17155 :=
  (.conj cData23943 cData24050)

def cData24052 : TypedFormula cData17155 :=
  (.conj cData23912 cData24051)

def cData24053 : TypedFormula cData17155 :=
  (.conj cData23909 cData24052)

def cData24054 : TypedFormula cData17155 :=
  (.conj cData23906 cData24053)

def cData24055 : TypedFormula cData17155 :=
  (.conj cData23845 cData24054)

def cData24056 : TypedFormula cData17148 :=
  (.ex cData5 cData24055)

def cData24057 : TypedFormula cData17148 :=
  (.conj cData23822 cData24056)

def cData24058 : TypedFormula cData17148 :=
  (.conj cData23792 cData24057)

def cData24059 : TypedFormula cData23309 :=
  (.eq cData23730 cData23559)

def cData24060 : TypedFormula cData23308 :=
  (.ex cData16 cData24059)

def cData24061 : TypedFormula cData17148 :=
  (.all cData8 cData24060)

def cData24062 : TypedTerm cData17155 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData24063 : TypedTerm cData17155 cData7 :=
  (.fst cData24062)

def cData24064 : TypedFormula cData17155 :=
  (.eq cData24063 cData23905)

def cData24065 : TypedTerm cData17155 cData12 :=
  (.snd cData24062)

def cData24066 : TypedTerm cData17155 cData7 :=
  (.fst cData24065)

def cData24067 : TypedFormula cData17155 :=
  (.eq cData24066 cData24063)

def cData24068 : TypedTerm cData17155 cData11 :=
  (.snd cData24065)

def cData24069 : TypedTerm cData17155 cData4 :=
  (.fst cData24068)

def cData24070 : TypedFormula cData17155 :=
  (.eq cData24069 cData23843)

def cData24071 : TypedTerm cData17155 cData10 :=
  (.snd cData24068)

def cData24072 : TypedTerm cData17155 cData5 :=
  (.fst cData24071)

def cData24073 : TypedFormula cData17155 :=
  (.eq cData24072 cData23942)

def cData24074 : TypedTerm cData23945 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData24075 : TypedTerm cData23945 cData12 :=
  (.snd cData24074)

def cData24076 : TypedTerm cData23945 cData11 :=
  (.snd cData24075)

def cData24077 : TypedTerm cData23945 cData10 :=
  (.snd cData24076)

def cData24078 : TypedTerm cData23945 cData9 :=
  (.snd cData24077)

def cData24079 : TypedTerm cData23945 cData6 :=
  (.app cData24078 cData23950)

def cData24080 : TypedFormula cData23945 :=
  (.eq cData24079 cData24046)

def cData24081 : TypedFormula cData23945 :=
  (.imp cData23982 cData24080)

def cData24082 : TypedFormula cData23944 :=
  (.all cData16 cData24081)

def cData24083 : TypedFormula cData17155 :=
  (.all cData8 cData24082)

def cData24084 : TypedFormula cData17155 :=
  (.conj cData24073 cData24083)

def cData24085 : TypedFormula cData17155 :=
  (.conj cData24070 cData24084)

def cData24086 : TypedFormula cData17155 :=
  (.conj cData24067 cData24085)

def cData24087 : TypedFormula cData17155 :=
  (.conj cData24064 cData24086)

def cData24088 : TypedFormula cData17155 :=
  (.conj cData23845 cData24087)

def cData24089 : TypedFormula cData17148 :=
  (.ex cData5 cData24088)

def cData24090 : TypedFormula cData17148 :=
  (.conj cData23822 cData24089)

def cData24091 : TypedFormula cData17148 :=
  (.conj cData24061 cData24090)

def cData24092 : TypedTerm cData17155 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData24093 : TypedFormula cData17155 :=
  (.eq cData23829 cData24092)

def cData24094 : TypedFormula cData17155 :=
  (.imp cData23845 cData24093)

def cData24095 : TypedFormula cData17148 :=
  (.all cData5 cData24094)

def cData24096 : TypedFormula cData23308 :=
  (.ex cData16 cData23560)

def cData24097 : TypedFormula cData17148 :=
  (.all cData8 cData24096)

def cData24098 : TypedTerm cData23309 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData24099 : TypedTerm cData23309 cData12 :=
  (.snd cData24098)

def cData24100 : TypedTerm cData23309 cData11 :=
  (.snd cData24099)

def cData24101 : TypedTerm cData23309 cData10 :=
  (.snd cData24100)

def cData24102 : TypedTerm cData23309 cData9 :=
  (.snd cData24101)

def cData24103 : TypedTerm cData23309 cData6 :=
  (.app cData24102 cData23314)

def cData24104 : TypedTerm cData23318 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData24105 : TypedTerm cData23318 cData4 :=
  (.ite cData24104 cData23336 cData23341)

def cData24106 : TypedTerm cData23318 cData4 :=
  (.mul cData23320 cData24105)

def cData24107 : TypedTerm cData23316 cData4 :=
  (.sum cData23317 cData24106)

def cData24108 : TypedTerm cData23309 cData6 :=
  (.lam cData24107)

def cData24109 : TypedFormula cData23309 :=
  (.eq cData24103 cData24108)

def cData24110 : TypedFormula cData23308 :=
  (.ex cData16 cData24109)

def cData24111 : TypedFormula cData17148 :=
  (.all cData8 cData24110)

def cData24112 : TypedTerm cData17148 cData7 :=
  (.fst cData21978)

def cData24113 : TypedTerm cData23206 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData24114 : TypedTerm cData23206 cData4 :=
  (.ite cData24113 cData23803 cData23808)

def cData24115 : TypedTerm cData17155 cData6 :=
  (.lam cData24114)

def cData24116 : TypedTerm cData17148 cData7 :=
  (.lam cData24115)

def cData24117 : TypedFormula cData17148 :=
  (.eq cData24112 cData24116)

def cData24118 : TypedTerm cData17148 cData4 :=
  (.fst cData21979)

def cData24119 : TypedTerm cData17148 cData4 :=
  (.star cData24118)

def cData24120 : TypedTerm cData17148 cData4 :=
  (.mul cData24119 cData24118)

def cData24121 : TypedFormula cData17148 :=
  (.eq cData24120 cData23815)

def cData24122 : TypedTerm cData17148 cData5 :=
  (.fst cData21980)

def cData24123 : TypedTerm cData17148 cData4 :=
  (.fst cData24122)

def cData24124 : TypedTerm cData17148 cData4 :=
  (.star cData24123)

def cData24125 : TypedTerm cData17148 cData4 :=
  (.mul cData24124 cData24123)

def cData24126 : TypedTerm cData17148 cData4 :=
  (.snd cData24122)

def cData24127 : TypedTerm cData17148 cData4 :=
  (.star cData24126)

def cData24128 : TypedTerm cData17148 cData4 :=
  (.mul cData24127 cData24126)

def cData24129 : TypedTerm cData17148 cData4 :=
  (.add cData24125 cData24128)

def cData24130 : TypedFormula cData17148 :=
  (.eq cData24129 cData23815)

def cData24131 : TypedFormula cData17148 :=
  (.conj cData24121 cData24130)

def cData24132 : TypedFormula cData17148 :=
  (.conj cData24117 cData24131)

def cData24133 : TypedTerm cData17155 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData24134 : TypedTerm cData17155 cData11 :=
  (.snd cData24133)

def cData24135 : TypedTerm cData17155 cData10 :=
  (.snd cData24134)

def cData24136 : TypedTerm cData17155 cData5 :=
  (.fst cData24135)

def cData24137 : TypedTerm cData17155 cData4 :=
  (.fst cData24136)

def cData24138 : TypedTerm cData17155 cData4 :=
  (.star cData24137)

def cData24139 : TypedTerm cData17155 cData4 :=
  (.mul cData24138 cData23830)

def cData24140 : TypedTerm cData17155 cData4 :=
  (.snd cData24136)

def cData24141 : TypedTerm cData17155 cData4 :=
  (.star cData24140)

def cData24142 : TypedTerm cData17155 cData4 :=
  (.mul cData24141 cData23834)

def cData24143 : TypedTerm cData17155 cData4 :=
  (.add cData24139 cData24142)

def cData24144 : TypedFormula cData17155 :=
  (.eq cData24143 cData23837)

def cData24145 : TypedTerm cData17155 cData4 :=
  (.mul cData24137 cData23834)

def cData24146 : TypedTerm cData17155 cData4 :=
  (.mul cData24140 cData23830)

def cData24147 : TypedTerm cData17155 cData4 :=
  (.neg cData24146)

def cData24148 : TypedTerm cData17155 cData4 :=
  (.add cData24145 cData24147)

def cData24149 : TypedTerm cData17155 cData4 :=
  (.fst cData24134)

def cData24150 : TypedFormula cData17155 :=
  (.eq cData24148 cData24149)

def cData24151 : TypedFormula cData17155 :=
  (.conj cData24144 cData24150)

def cData24152 : TypedTerm cData17155 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData24153 : TypedTerm cData17155 cData7 :=
  (.fst cData24152)

def cData24154 : TypedTerm cData23848 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData24155 : TypedTerm cData23848 cData7 :=
  (.fst cData24154)

def cData24156 : TypedTerm cData23848 cData11 :=
  (.snd cData24154)

def cData24157 : TypedTerm cData23848 cData10 :=
  (.snd cData24156)

def cData24158 : TypedTerm cData23848 cData5 :=
  (.fst cData24157)

def cData24159 : TypedTerm cData23848 cData4 :=
  (.fst cData24158)

def cData24160 : TypedTerm cData23848 cData4 :=
  (.mul cData24159 cData23857)

def cData24161 : TypedTerm cData23848 cData4 :=
  (.star cData24159)

def cData24162 : TypedTerm cData23848 cData4 :=
  (.mul cData23856 cData24161)

def cData24163 : TypedTerm cData23848 cData4 :=
  (.neg cData24162)

def cData24164 : TypedTerm cData23848 cData4 :=
  (.add cData24160 cData24163)

def cData24165 : TypedTerm cData23848 cData4 :=
  (.snd cData24158)

def cData24166 : TypedTerm cData23848 cData4 :=
  (.mul cData24165 cData23865)

def cData24167 : TypedTerm cData23848 cData4 :=
  (.star cData24165)

def cData24168 : TypedTerm cData23848 cData4 :=
  (.mul cData23864 cData24167)

def cData24169 : TypedTerm cData23848 cData4 :=
  (.neg cData24168)

def cData24170 : TypedTerm cData23848 cData4 :=
  (.add cData24166 cData24169)

def cData24171 : TypedTerm cData23848 cData4 :=
  (.add cData24164 cData24170)

def cData24172 : TypedTerm cData23848 cData4 :=
  (.add cData24164 cData24171)

def cData24173 : TypedTerm cData23848 cData4 :=
  (.mul cData24172 cData23874)

def cData24174 : TypedTerm cData23848 cData4 :=
  (.mul cData24159 cData23865)

def cData24175 : TypedTerm cData23848 cData4 :=
  (.mul cData23856 cData24167)

def cData24176 : TypedTerm cData23848 cData4 :=
  (.neg cData24175)

def cData24177 : TypedTerm cData23848 cData4 :=
  (.add cData24174 cData24176)

def cData24178 : TypedTerm cData23848 cData4 :=
  (.mul cData24177 cData23880)

def cData24179 : TypedTerm cData23848 cData4 :=
  (.add cData24173 cData24178)

def cData24180 : TypedTerm cData23848 cData4 :=
  (.mul cData24165 cData23857)

def cData24181 : TypedTerm cData23848 cData4 :=
  (.mul cData23864 cData24161)

def cData24182 : TypedTerm cData23848 cData4 :=
  (.neg cData24181)

def cData24183 : TypedTerm cData23848 cData4 :=
  (.add cData24180 cData24182)

def cData24184 : TypedTerm cData23848 cData4 :=
  (.mul cData24183 cData23874)

def cData24185 : TypedTerm cData23848 cData4 :=
  (.add cData24170 cData24171)

def cData24186 : TypedTerm cData23848 cData4 :=
  (.mul cData24185 cData23880)

def cData24187 : TypedTerm cData23848 cData4 :=
  (.add cData24184 cData24186)

def cData24188 : TypedTerm cData23848 cData5 :=
  (.pair cData24179 cData24187)

def cData24189 : TypedTerm cData23848 cData6 :=
  (.app cData24155 cData24188)

def cData24190 : TypedTerm cData23848 cData4 :=
  (.mul cData24172 cData23894)

def cData24191 : TypedTerm cData23848 cData4 :=
  (.mul cData24177 cData23896)

def cData24192 : TypedTerm cData23848 cData4 :=
  (.add cData24190 cData24191)

def cData24193 : TypedTerm cData23848 cData4 :=
  (.mul cData24183 cData23894)

def cData24194 : TypedTerm cData23848 cData4 :=
  (.mul cData24185 cData23896)

def cData24195 : TypedTerm cData23848 cData4 :=
  (.add cData24193 cData24194)

def cData24196 : TypedTerm cData23848 cData5 :=
  (.pair cData24192 cData24195)

def cData24197 : TypedTerm cData23848 cData4 :=
  (.app cData24189 cData24196)

def cData24198 : TypedTerm cData23206 cData6 :=
  (.lam cData24197)

def cData24199 : TypedTerm cData17155 cData7 :=
  (.lam cData24198)

def cData24200 : TypedFormula cData17155 :=
  (.eq cData24153 cData24199)

def cData24201 : TypedTerm cData17155 cData12 :=
  (.snd cData24152)

def cData24202 : TypedTerm cData17155 cData7 :=
  (.fst cData24201)

def cData24203 : TypedFormula cData17155 :=
  (.eq cData24202 cData24153)

def cData24204 : TypedTerm cData17155 cData11 :=
  (.snd cData24201)

def cData24205 : TypedTerm cData17155 cData4 :=
  (.fst cData24204)

def cData24206 : TypedFormula cData17155 :=
  (.eq cData24205 cData24149)

def cData24207 : TypedTerm cData17155 cData10 :=
  (.snd cData24204)

def cData24208 : TypedTerm cData17155 cData5 :=
  (.fst cData24207)

def cData24209 : TypedTerm cData17155 cData4 :=
  (.mul cData24137 cData23915)

def cData24210 : TypedTerm cData17155 cData4 :=
  (.mul cData23830 cData24138)

def cData24211 : TypedTerm cData17155 cData4 :=
  (.neg cData24210)

def cData24212 : TypedTerm cData17155 cData4 :=
  (.add cData24209 cData24211)

def cData24213 : TypedTerm cData17155 cData4 :=
  (.mul cData24140 cData23920)

def cData24214 : TypedTerm cData17155 cData4 :=
  (.mul cData23834 cData24141)

def cData24215 : TypedTerm cData17155 cData4 :=
  (.neg cData24214)

def cData24216 : TypedTerm cData17155 cData4 :=
  (.add cData24213 cData24215)

def cData24217 : TypedTerm cData17155 cData4 :=
  (.add cData24212 cData24216)

def cData24218 : TypedTerm cData17155 cData4 :=
  (.add cData24212 cData24217)

def cData24219 : TypedTerm cData17155 cData4 :=
  (.mul cData24218 cData24137)

def cData24220 : TypedTerm cData17155 cData4 :=
  (.mul cData24137 cData23920)

def cData24221 : TypedTerm cData17155 cData4 :=
  (.mul cData23830 cData24141)

def cData24222 : TypedTerm cData17155 cData4 :=
  (.neg cData24221)

def cData24223 : TypedTerm cData17155 cData4 :=
  (.add cData24220 cData24222)

def cData24224 : TypedTerm cData17155 cData4 :=
  (.mul cData24223 cData24140)

def cData24225 : TypedTerm cData17155 cData4 :=
  (.add cData24219 cData24224)

def cData24226 : TypedTerm cData17155 cData4 :=
  (.mul cData24140 cData23915)

def cData24227 : TypedTerm cData17155 cData4 :=
  (.mul cData23834 cData24138)

def cData24228 : TypedTerm cData17155 cData4 :=
  (.neg cData24227)

def cData24229 : TypedTerm cData17155 cData4 :=
  (.add cData24226 cData24228)

def cData24230 : TypedTerm cData17155 cData4 :=
  (.mul cData24229 cData24137)

def cData24231 : TypedTerm cData17155 cData4 :=
  (.add cData24216 cData24217)

def cData24232 : TypedTerm cData17155 cData4 :=
  (.mul cData24231 cData24140)

def cData24233 : TypedTerm cData17155 cData4 :=
  (.add cData24230 cData24232)

def cData24234 : TypedTerm cData17155 cData5 :=
  (.pair cData24225 cData24233)

def cData24235 : TypedFormula cData17155 :=
  (.eq cData24208 cData24234)

def cData24236 : TypedTerm cData23945 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData24237 : TypedTerm cData23945 cData11 :=
  (.snd cData24236)

def cData24238 : TypedTerm cData23945 cData10 :=
  (.snd cData24237)

def cData24239 : TypedTerm cData23945 cData9 :=
  (.snd cData24238)

def cData24240 : TypedTerm cData23945 cData6 :=
  (.app cData24239 cData23950)

def cData24241 : TypedTerm cData23954 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData24242 : TypedTerm cData23954 cData4 :=
  (.ite cData24241 cData23972 cData23977)

def cData24243 : TypedTerm cData23954 cData4 :=
  (.mul cData23956 cData24242)

def cData24244 : TypedTerm cData23952 cData4 :=
  (.sum cData23953 cData24243)

def cData24245 : TypedTerm cData23945 cData6 :=
  (.lam cData24244)

def cData24246 : TypedFormula cData23945 :=
  (.eq cData24240 cData24245)

def cData24247 : TypedTerm cData23945 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData24248 : TypedTerm cData23945 cData12 :=
  (.snd cData24247)

def cData24249 : TypedTerm cData23945 cData11 :=
  (.snd cData24248)

def cData24250 : TypedTerm cData23945 cData10 :=
  (.snd cData24249)

def cData24251 : TypedTerm cData23945 cData9 :=
  (.snd cData24250)

def cData24252 : TypedTerm cData23945 cData6 :=
  (.app cData24251 cData23950)

def cData24253 : TypedTerm cData23954 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData24254 : TypedTerm cData23954 cData11 :=
  (.snd cData24253)

def cData24255 : TypedTerm cData23954 cData10 :=
  (.snd cData24254)

def cData24256 : TypedTerm cData23954 cData5 :=
  (.fst cData24255)

def cData24257 : TypedTerm cData23954 cData4 :=
  (.fst cData24256)

def cData24258 : TypedTerm cData23954 cData4 :=
  (.mul cData24257 cData23996)

def cData24259 : TypedTerm cData23954 cData4 :=
  (.star cData24257)

def cData24260 : TypedTerm cData23954 cData4 :=
  (.mul cData23995 cData24259)

def cData24261 : TypedTerm cData23954 cData4 :=
  (.neg cData24260)

def cData24262 : TypedTerm cData23954 cData4 :=
  (.add cData24258 cData24261)

def cData24263 : TypedTerm cData23954 cData4 :=
  (.snd cData24256)

def cData24264 : TypedTerm cData23954 cData4 :=
  (.mul cData24263 cData24004)

def cData24265 : TypedTerm cData23954 cData4 :=
  (.star cData24263)

def cData24266 : TypedTerm cData23954 cData4 :=
  (.mul cData24003 cData24265)

def cData24267 : TypedTerm cData23954 cData4 :=
  (.neg cData24266)

def cData24268 : TypedTerm cData23954 cData4 :=
  (.add cData24264 cData24267)

def cData24269 : TypedTerm cData23954 cData4 :=
  (.add cData24262 cData24268)

def cData24270 : TypedTerm cData23954 cData4 :=
  (.add cData24262 cData24269)

def cData24271 : TypedTerm cData23954 cData4 :=
  (.mul cData24270 cData23962)

def cData24272 : TypedTerm cData23954 cData4 :=
  (.mul cData24257 cData24004)

def cData24273 : TypedTerm cData23954 cData4 :=
  (.mul cData23995 cData24265)

def cData24274 : TypedTerm cData23954 cData4 :=
  (.neg cData24273)

def cData24275 : TypedTerm cData23954 cData4 :=
  (.add cData24272 cData24274)

def cData24276 : TypedTerm cData23954 cData4 :=
  (.mul cData24275 cData23966)

def cData24277 : TypedTerm cData23954 cData4 :=
  (.add cData24271 cData24276)

def cData24278 : TypedTerm cData23954 cData4 :=
  (.mul cData24263 cData23996)

def cData24279 : TypedTerm cData23954 cData4 :=
  (.mul cData24003 cData24259)

def cData24280 : TypedTerm cData23954 cData4 :=
  (.neg cData24279)

def cData24281 : TypedTerm cData23954 cData4 :=
  (.add cData24278 cData24280)

def cData24282 : TypedTerm cData23954 cData4 :=
  (.mul cData24281 cData23962)

def cData24283 : TypedTerm cData23954 cData4 :=
  (.add cData24268 cData24269)

def cData24284 : TypedTerm cData23954 cData4 :=
  (.mul cData24283 cData23966)

def cData24285 : TypedTerm cData23954 cData4 :=
  (.add cData24282 cData24284)

def cData24286 : TypedTerm cData23954 cData5 :=
  (.pair cData24277 cData24285)

def cData24287 : TypedTerm cData23954 cData4 :=
  (.fst cData24286)

def cData24288 : TypedTerm cData23954 cData4 :=
  (.star cData24287)

def cData24289 : TypedTerm cData23954 cData4 :=
  (.mul cData23960 cData24288)

def cData24290 : TypedTerm cData23954 cData4 :=
  (.snd cData24286)

def cData24291 : TypedTerm cData23954 cData4 :=
  (.star cData24290)

def cData24292 : TypedTerm cData23954 cData4 :=
  (.mul cData23965 cData24291)

def cData24293 : TypedTerm cData23954 cData4 :=
  (.add cData24289 cData24292)

def cData24294 : TypedTerm cData23954 cData4 :=
  (.add cData23958 cData24293)

def cData24295 : TypedTerm cData23954 cData4 :=
  (.mul cData24294 cData24294)

def cData24296 : TypedTerm cData23954 cData4 :=
  (.mul cData24295 cData24294)

def cData24297 : TypedTerm cData23954 cData4 :=
  (.neg cData24293)

def cData24298 : TypedTerm cData23954 cData4 :=
  (.add cData23958 cData24297)

def cData24299 : TypedTerm cData23954 cData4 :=
  (.mul cData24298 cData24298)

def cData24300 : TypedTerm cData23954 cData4 :=
  (.mul cData24299 cData24298)

def cData24301 : TypedTerm cData23954 cData4 :=
  (.inv cData24300)

def cData24302 : TypedTerm cData23954 cData4 :=
  (.ite cData24241 cData24296 cData24301)

def cData24303 : TypedTerm cData23954 cData4 :=
  (.mul cData23956 cData24302)

def cData24304 : TypedTerm cData23952 cData4 :=
  (.sum cData23953 cData24303)

def cData24305 : TypedTerm cData23945 cData6 :=
  (.lam cData24304)

def cData24306 : TypedFormula cData23945 :=
  (.eq cData24252 cData24305)

def cData24307 : TypedFormula cData23945 :=
  (.imp cData24246 cData24306)

def cData24308 : TypedFormula cData23944 :=
  (.all cData16 cData24307)

def cData24309 : TypedFormula cData17155 :=
  (.all cData8 cData24308)

def cData24310 : TypedFormula cData17155 :=
  (.conj cData24235 cData24309)

def cData24311 : TypedFormula cData17155 :=
  (.conj cData24206 cData24310)

def cData24312 : TypedFormula cData17155 :=
  (.conj cData24203 cData24311)

def cData24313 : TypedFormula cData17155 :=
  (.conj cData24200 cData24312)

def cData24314 : TypedFormula cData17155 :=
  (.conj cData24151 cData24313)

def cData24315 : TypedFormula cData17148 :=
  (.ex cData5 cData24314)

def cData24316 : TypedFormula cData17148 :=
  (.conj cData24132 cData24315)

def cData24317 : TypedFormula cData17148 :=
  (.conj cData24111 cData24316)

def cData24318 : TypedTerm cData17148 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData24319 : TypedTerm cData17148 cData4 :=
  (.fst cData24318)

def cData24320 : TypedTerm cData17148 cData4 :=
  (.mul cData24124 cData24319)

def cData24321 : TypedTerm cData17148 cData4 :=
  (.snd cData24318)

def cData24322 : TypedTerm cData17148 cData4 :=
  (.mul cData24127 cData24321)

def cData24323 : TypedTerm cData17148 cData4 :=
  (.add cData24320 cData24322)

def cData24324 : TypedFormula cData17148 :=
  (.eq cData24323 cData23454)

def cData24325 : TypedTerm cData17148 cData4 :=
  (.mul cData24123 cData24321)

def cData24326 : TypedTerm cData17148 cData4 :=
  (.mul cData24126 cData24319)

def cData24327 : TypedTerm cData17148 cData4 :=
  (.neg cData24326)

def cData24328 : TypedTerm cData17148 cData4 :=
  (.add cData24325 cData24327)

def cData24329 : TypedFormula cData17148 :=
  (.eq cData24328 cData24118)

def cData24330 : TypedFormula cData17148 :=
  (.conj cData24324 cData24329)

def cData24331 : TypedTerm cData17155 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData24332 : TypedFormula cData17155 :=
  (.eq cData23829 cData24331)

def cData24333 : TypedFormula cData17155 :=
  (.imp cData24151 cData24332)

def cData24334 : TypedFormula cData17148 :=
  (.all cData5 cData24333)

def cData24335 : TypedFormula cData17148 :=
  (.conj cData24330 cData24334)

def cData24336 : TypedTerm cData23309 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData24337 : TypedTerm cData23309 cData11 :=
  (.snd cData24336)

def cData24338 : TypedTerm cData23309 cData10 :=
  (.snd cData24337)

def cData24339 : TypedTerm cData23309 cData9 :=
  (.snd cData24338)

def cData24340 : TypedTerm cData23309 cData6 :=
  (.app cData24339 cData23314)

def cData24341 : TypedFormula cData23309 :=
  (.eq cData24340 cData24108)

def cData24342 : TypedFormula cData23308 :=
  (.ex cData16 cData24341)

def cData24343 : TypedFormula cData17148 :=
  (.all cData8 cData24342)

def cData24344 : TypedFormula cData17148 :=
  (.conj cData24343 cData24132)

def cData24345 : List (TypedFormula cData17148) :=
  [cData17185, cData23418, cData23440, cData23442, cData23633, cData23789, cData24058, cData24091, cData24095, cData24097, cData24317, cData24335, cData24344]

def cData24346 : TypedFormula cData17148 :=
  (.eq cData17304 cData17388)

def cData24347 : List Ty :=
  [cData16, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData24348 : TypedTerm cData24347 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData24349 : TypedTerm cData24347 cData11 :=
  (.snd cData24348)

def cData24350 : TypedTerm cData24347 cData10 :=
  (.snd cData24349)

def cData24351 : TypedTerm cData24347 cData9 :=
  (.snd cData24350)

def cData24352 : TypedTerm cData24347 cData8 :=
  (.bound (.succ (.succ .zero)))

def cData24353 : TypedTerm cData24347 cData6 :=
  (.app cData24351 cData24352)

def cData24354 : List Ty :=
  [cData5, cData16, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData24355 : TypedTerm cData24354 cData16 :=
  (.bound (.succ .zero))

def cData24356 : List Ty :=
  [cData15, cData5, cData16, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData24357 : TypedTerm cData24356 cData15 :=
  (.bound .zero)

def cData24358 : TypedTerm cData24356 cData4 :=
  (.fst cData24357)

def cData24359 : TypedTerm cData24356 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData24360 : TypedTerm cData24356 cData4 :=
  .one

def cData24361 : TypedTerm cData24356 cData5 :=
  (.bound (.succ .zero))

def cData24362 : TypedTerm cData24356 cData4 :=
  (.fst cData24361)

def cData24363 : TypedTerm cData24356 cData5 :=
  (.snd cData24357)

def cData24364 : TypedTerm cData24356 cData4 :=
  (.fst cData24363)

def cData24365 : TypedTerm cData24356 cData4 :=
  (.star cData24364)

def cData24366 : TypedTerm cData24356 cData4 :=
  (.mul cData24362 cData24365)

def cData24367 : TypedTerm cData24356 cData4 :=
  (.snd cData24361)

def cData24368 : TypedTerm cData24356 cData4 :=
  (.snd cData24363)

def cData24369 : TypedTerm cData24356 cData4 :=
  (.star cData24368)

def cData24370 : TypedTerm cData24356 cData4 :=
  (.mul cData24367 cData24369)

def cData24371 : TypedTerm cData24356 cData4 :=
  (.add cData24366 cData24370)

def cData24372 : TypedTerm cData24356 cData4 :=
  (.add cData24360 cData24371)

def cData24373 : TypedTerm cData24356 cData4 :=
  (.mul cData24372 cData24372)

def cData24374 : TypedTerm cData24356 cData4 :=
  (.mul cData24373 cData24372)

def cData24375 : TypedTerm cData24356 cData4 :=
  (.neg cData24371)

def cData24376 : TypedTerm cData24356 cData4 :=
  (.add cData24360 cData24375)

def cData24377 : TypedTerm cData24356 cData4 :=
  (.mul cData24376 cData24376)

def cData24378 : TypedTerm cData24356 cData4 :=
  (.mul cData24377 cData24376)

def cData24379 : TypedTerm cData24356 cData4 :=
  (.inv cData24378)

def cData24380 : TypedTerm cData24356 cData4 :=
  (.ite cData24359 cData24374 cData24379)

def cData24381 : TypedTerm cData24356 cData4 :=
  (.mul cData24358 cData24380)

def cData24382 : TypedTerm cData24354 cData4 :=
  (.sum cData24355 cData24381)

def cData24383 : TypedTerm cData24347 cData6 :=
  (.lam cData24382)

def cData24384 : TypedFormula cData24347 :=
  (.eq cData24353 cData24383)

def cData24385 : TypedTerm cData24347 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData24386 : TypedTerm cData24347 cData12 :=
  (.snd cData24385)

def cData24387 : TypedTerm cData24347 cData11 :=
  (.snd cData24386)

def cData24388 : TypedTerm cData24347 cData10 :=
  (.snd cData24387)

def cData24389 : TypedTerm cData24347 cData9 :=
  (.snd cData24388)

def cData24390 : TypedTerm cData24347 cData6 :=
  (.app cData24389 cData24352)

def cData24391 : TypedTerm cData24356 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData24392 : TypedTerm cData24356 cData11 :=
  (.snd cData24391)

def cData24393 : TypedTerm cData24356 cData10 :=
  (.snd cData24392)

def cData24394 : TypedTerm cData24356 cData5 :=
  (.fst cData24393)

def cData24395 : TypedTerm cData24356 cData4 :=
  (.fst cData24394)

def cData24396 : TypedTerm cData24356 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData24397 : TypedTerm cData24356 cData4 :=
  (.fst cData24396)

def cData24398 : TypedTerm cData24356 cData4 :=
  (.star cData24397)

def cData24399 : TypedTerm cData24356 cData4 :=
  (.mul cData24395 cData24398)

def cData24400 : TypedTerm cData24356 cData4 :=
  (.star cData24395)

def cData24401 : TypedTerm cData24356 cData4 :=
  (.mul cData24397 cData24400)

def cData24402 : TypedTerm cData24356 cData4 :=
  (.neg cData24401)

def cData24403 : TypedTerm cData24356 cData4 :=
  (.add cData24399 cData24402)

def cData24404 : TypedTerm cData24356 cData4 :=
  (.snd cData24394)

def cData24405 : TypedTerm cData24356 cData4 :=
  (.snd cData24396)

def cData24406 : TypedTerm cData24356 cData4 :=
  (.star cData24405)

def cData24407 : TypedTerm cData24356 cData4 :=
  (.mul cData24404 cData24406)

def cData24408 : TypedTerm cData24356 cData4 :=
  (.star cData24404)

def cData24409 : TypedTerm cData24356 cData4 :=
  (.mul cData24405 cData24408)

def cData24410 : TypedTerm cData24356 cData4 :=
  (.neg cData24409)

def cData24411 : TypedTerm cData24356 cData4 :=
  (.add cData24407 cData24410)

def cData24412 : TypedTerm cData24356 cData4 :=
  (.add cData24403 cData24411)

def cData24413 : TypedTerm cData24356 cData4 :=
  (.add cData24403 cData24412)

def cData24414 : TypedTerm cData24356 cData4 :=
  (.mul cData24413 cData24364)

def cData24415 : TypedTerm cData24356 cData4 :=
  (.mul cData24395 cData24406)

def cData24416 : TypedTerm cData24356 cData4 :=
  (.mul cData24397 cData24408)

def cData24417 : TypedTerm cData24356 cData4 :=
  (.neg cData24416)

def cData24418 : TypedTerm cData24356 cData4 :=
  (.add cData24415 cData24417)

def cData24419 : TypedTerm cData24356 cData4 :=
  (.mul cData24418 cData24368)

def cData24420 : TypedTerm cData24356 cData4 :=
  (.add cData24414 cData24419)

def cData24421 : TypedTerm cData24356 cData4 :=
  (.mul cData24404 cData24398)

def cData24422 : TypedTerm cData24356 cData4 :=
  (.mul cData24405 cData24400)

def cData24423 : TypedTerm cData24356 cData4 :=
  (.neg cData24422)

def cData24424 : TypedTerm cData24356 cData4 :=
  (.add cData24421 cData24423)

def cData24425 : TypedTerm cData24356 cData4 :=
  (.mul cData24424 cData24364)

def cData24426 : TypedTerm cData24356 cData4 :=
  (.add cData24411 cData24412)

def cData24427 : TypedTerm cData24356 cData4 :=
  (.mul cData24426 cData24368)

def cData24428 : TypedTerm cData24356 cData4 :=
  (.add cData24425 cData24427)

def cData24429 : TypedTerm cData24356 cData5 :=
  (.pair cData24420 cData24428)

def cData24430 : TypedTerm cData24356 cData4 :=
  (.fst cData24429)

def cData24431 : TypedTerm cData24356 cData4 :=
  (.star cData24430)

def cData24432 : TypedTerm cData24356 cData4 :=
  (.mul cData24362 cData24431)

def cData24433 : TypedTerm cData24356 cData4 :=
  (.snd cData24429)

def cData24434 : TypedTerm cData24356 cData4 :=
  (.star cData24433)

def cData24435 : TypedTerm cData24356 cData4 :=
  (.mul cData24367 cData24434)

def cData24436 : TypedTerm cData24356 cData4 :=
  (.add cData24432 cData24435)

def cData24437 : TypedTerm cData24356 cData4 :=
  (.add cData24360 cData24436)

def cData24438 : TypedTerm cData24356 cData4 :=
  (.mul cData24437 cData24437)

def cData24439 : TypedTerm cData24356 cData4 :=
  (.mul cData24438 cData24437)

def cData24440 : TypedTerm cData24356 cData4 :=
  (.neg cData24436)

def cData24441 : TypedTerm cData24356 cData4 :=
  (.add cData24360 cData24440)

def cData24442 : TypedTerm cData24356 cData4 :=
  (.mul cData24441 cData24441)

def cData24443 : TypedTerm cData24356 cData4 :=
  (.mul cData24442 cData24441)

def cData24444 : TypedTerm cData24356 cData4 :=
  (.inv cData24443)

def cData24445 : TypedTerm cData24356 cData4 :=
  (.ite cData24359 cData24439 cData24444)

def cData24446 : TypedTerm cData24356 cData4 :=
  (.mul cData24358 cData24445)

def cData24447 : TypedTerm cData24354 cData4 :=
  (.sum cData24355 cData24446)

def cData24448 : TypedTerm cData24347 cData6 :=
  (.lam cData24447)

def cData24449 : TypedFormula cData24347 :=
  (.eq cData24390 cData24448)

def cData24450 : TypedFormula cData24347 :=
  (.imp cData24384 cData24449)

def cData24451 : TypedFormula cData17148 :=
  (.all cData16 cData24450)

def cProof287 : P :=
  (.hyp 2)

theorem cAccepted287 : checkTyped inferRule cData17148 cData24345 cData23440 cProof287 = true :=
  by decide +kernel
end Concise.NativeJointCompositionalCertificate
