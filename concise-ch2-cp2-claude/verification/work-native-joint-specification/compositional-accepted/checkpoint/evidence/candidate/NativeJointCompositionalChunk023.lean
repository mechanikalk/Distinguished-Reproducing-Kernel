import NativeJointCompositionalChunk022

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof368 : P :=
  (.hyp 0)

theorem cAccepted368 : checkTyped inferRule cData1330 cData11086 cData1655 cProof368 = true :=
  by decide +kernel

def cData24522 : Formula :=
  (.conj (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.snd (.bound 2))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.conj (.conj (.eq (.fst (.bound 2)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 5) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 2)))) (.fst (.snd (.bound 2)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.fst (.snd (.snd (.bound 2))))))) .one))) (.ex (.prod .scalar .scalar) (.conj (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 3)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 3)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.fst (.bound 0))))) (.fst (.snd (.bound 3))))) (.conj (.eq (.fst (.bound 1)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0))))))))) (.conj (.eq (.fst (.snd (.bound 1))) (.fst (.bound 1))) (.conj (.eq (.fst (.snd (.snd (.bound 1)))) (.fst (.snd (.bound 3)))) (.conj (.eq (.fst (.snd (.snd (.snd (.bound 1))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))))) (.all .index (.all (.list (.prod .scalar (.prod .scalar .scalar))) (.imp (.eq (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))) (.eq (.app (.snd (.snd (.snd (.snd (.bound 3))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))))))))))))))))))))

def cProof369 : P :=
  (.impElim cData24522 cProof367 cProof368)

theorem cAccepted369 : checkTyped inferRule cData1330 cData11086 cData11558 cProof369 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData1330 cData11086 cData11558 cData1655 cData24522 cProof367 cProof368 (by rfl) cAccepted367 cAccepted368)

def cData24523 : TypedFormula cData1330 :=
  (.imp cData11070 cData11557)

def cData24524 : TypedFormula cData1330 :=
  (.imp cData1419 cData24523)

def cData24525 : TypedFormula cData1330 :=
  (.imp cData11083 cData24524)

def cData24526 : TypedFormula cData1541 :=
  (.ex cData16 cData1579)

def cData24527 : TypedFormula cData1375 :=
  (.all cData8 cData24526)

def cData24528 : TypedTerm cData1375 cData7 :=
  (.fst cData1420)

def cData24529 : TypedTerm cData1445 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData24530 : TypedTerm cData1445 cData4 :=
  .one

def cData24531 : TypedTerm cData1445 cData4 :=
  (.star cData1491)

def cData24532 : TypedTerm cData1445 cData4 :=
  (.mul cData1471 cData24531)

def cData24533 : TypedTerm cData1445 cData4 :=
  (.star cData1493)

def cData24534 : TypedTerm cData1445 cData4 :=
  (.mul cData1477 cData24533)

def cData24535 : TypedTerm cData1445 cData4 :=
  (.add cData24532 cData24534)

def cData24536 : TypedTerm cData1445 cData4 :=
  (.add cData24530 cData24535)

def cData24537 : TypedTerm cData1445 cData4 :=
  (.mul cData24536 cData24536)

def cData24538 : TypedTerm cData1445 cData4 :=
  (.mul cData24537 cData24536)

def cData24539 : TypedTerm cData1445 cData4 :=
  (.neg cData24535)

def cData24540 : TypedTerm cData1445 cData4 :=
  (.add cData24530 cData24539)

def cData24541 : TypedTerm cData1445 cData4 :=
  (.mul cData24540 cData24540)

def cData24542 : TypedTerm cData1445 cData4 :=
  (.mul cData24541 cData24540)

def cData24543 : TypedTerm cData1445 cData4 :=
  (.inv cData24542)

def cData24544 : TypedTerm cData1445 cData4 :=
  (.ite cData24529 cData24538 cData24543)

def cData24545 : TypedTerm cData1376 cData6 :=
  (.lam cData24544)

def cData24546 : TypedTerm cData1375 cData7 :=
  (.lam cData24545)

def cData24547 : TypedFormula cData1375 :=
  (.eq cData24528 cData24546)

def cData24548 : TypedTerm cData1375 cData4 :=
  (.star cData1440)

def cData24549 : TypedTerm cData1375 cData4 :=
  (.mul cData24548 cData1440)

def cData24550 : TypedTerm cData1375 cData4 :=
  .one

def cData24551 : TypedFormula cData1375 :=
  (.eq cData24549 cData24550)

def cData24552 : TypedTerm cData1375 cData4 :=
  (.mul cData1425 cData1424)

def cData24553 : TypedTerm cData1375 cData4 :=
  (.mul cData1430 cData1429)

def cData24554 : TypedTerm cData1375 cData4 :=
  (.add cData24552 cData24553)

def cData24555 : TypedFormula cData1375 :=
  (.eq cData24554 cData24550)

def cData24556 : TypedFormula cData1375 :=
  (.conj cData24551 cData24555)

def cData24557 : TypedFormula cData1375 :=
  (.conj cData24547 cData24556)

def cData24558 : TypedTerm cData11388 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData24559 : TypedTerm cData11388 cData4 :=
  (.fst cData24558)

def cData24560 : TypedTerm cData11388 cData4 :=
  (.star cData24559)

def cData24561 : TypedTerm cData11388 cData4 :=
  (.mul cData11394 cData24560)

def cData24562 : TypedTerm cData11388 cData4 :=
  (.mul cData24559 cData11399)

def cData24563 : TypedTerm cData11388 cData4 :=
  (.neg cData24562)

def cData24564 : TypedTerm cData11388 cData4 :=
  (.add cData24561 cData24563)

def cData24565 : TypedTerm cData11388 cData4 :=
  (.snd cData24558)

def cData24566 : TypedTerm cData11388 cData4 :=
  (.star cData24565)

def cData24567 : TypedTerm cData11388 cData4 :=
  (.mul cData11403 cData24566)

def cData24568 : TypedTerm cData11388 cData4 :=
  (.mul cData24565 cData11407)

def cData24569 : TypedTerm cData11388 cData4 :=
  (.neg cData24568)

def cData24570 : TypedTerm cData11388 cData4 :=
  (.add cData24567 cData24569)

def cData24571 : TypedTerm cData11388 cData4 :=
  (.add cData24564 cData24570)

def cData24572 : TypedTerm cData11388 cData4 :=
  (.add cData24564 cData24571)

def cData24573 : TypedTerm cData11388 cData4 :=
  (.mul cData24572 cData11414)

def cData24574 : TypedTerm cData11388 cData4 :=
  (.mul cData11394 cData24566)

def cData24575 : TypedTerm cData11388 cData4 :=
  (.mul cData24559 cData11407)

def cData24576 : TypedTerm cData11388 cData4 :=
  (.neg cData24575)

def cData24577 : TypedTerm cData11388 cData4 :=
  (.add cData24574 cData24576)

def cData24578 : TypedTerm cData11388 cData4 :=
  (.mul cData24577 cData11420)

def cData24579 : TypedTerm cData11388 cData4 :=
  (.add cData24573 cData24578)

def cData24580 : TypedTerm cData11388 cData4 :=
  (.mul cData11403 cData24560)

def cData24581 : TypedTerm cData11388 cData4 :=
  (.mul cData24565 cData11399)

def cData24582 : TypedTerm cData11388 cData4 :=
  (.neg cData24581)

def cData24583 : TypedTerm cData11388 cData4 :=
  (.add cData24580 cData24582)

def cData24584 : TypedTerm cData11388 cData4 :=
  (.mul cData24583 cData11414)

def cData24585 : TypedTerm cData11388 cData4 :=
  (.add cData24570 cData24571)

def cData24586 : TypedTerm cData11388 cData4 :=
  (.mul cData24585 cData11420)

def cData24587 : TypedTerm cData11388 cData4 :=
  (.add cData24584 cData24586)

def cData24588 : TypedTerm cData11388 cData5 :=
  (.pair cData24579 cData24587)

def cData24589 : TypedTerm cData11388 cData6 :=
  (.app cData11390 cData24588)

def cData24590 : TypedTerm cData11388 cData4 :=
  (.mul cData24572 cData11434)

def cData24591 : TypedTerm cData11388 cData4 :=
  (.mul cData24577 cData11436)

def cData24592 : TypedTerm cData11388 cData4 :=
  (.add cData24590 cData24591)

def cData24593 : TypedTerm cData11388 cData4 :=
  (.mul cData24583 cData11434)

def cData24594 : TypedTerm cData11388 cData4 :=
  (.mul cData24585 cData11436)

def cData24595 : TypedTerm cData11388 cData4 :=
  (.add cData24593 cData24594)

def cData24596 : TypedTerm cData11388 cData5 :=
  (.pair cData24592 cData24595)

def cData24597 : TypedTerm cData11388 cData4 :=
  (.app cData24589 cData24596)

def cData24598 : TypedTerm cData1549 cData6 :=
  (.lam cData24597)

def cData24599 : TypedTerm cData1542 cData7 :=
  (.lam cData24598)

def cData24600 : TypedTerm cData1542 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData24601 : TypedTerm cData1542 cData4 :=
  (.fst cData24600)

def cData24602 : TypedTerm cData1542 cData4 :=
  (.star cData24601)

def cData24603 : TypedTerm cData1542 cData4 :=
  (.mul cData11448 cData24602)

def cData24604 : TypedTerm cData1542 cData4 :=
  (.mul cData24601 cData11453)

def cData24605 : TypedTerm cData1542 cData4 :=
  (.neg cData24604)

def cData24606 : TypedTerm cData1542 cData4 :=
  (.add cData24603 cData24605)

def cData24607 : TypedTerm cData1542 cData4 :=
  (.snd cData24600)

def cData24608 : TypedTerm cData1542 cData4 :=
  (.star cData24607)

def cData24609 : TypedTerm cData1542 cData4 :=
  (.mul cData11457 cData24608)

def cData24610 : TypedTerm cData1542 cData4 :=
  (.mul cData24607 cData11461)

def cData24611 : TypedTerm cData1542 cData4 :=
  (.neg cData24610)

def cData24612 : TypedTerm cData1542 cData4 :=
  (.add cData24609 cData24611)

def cData24613 : TypedTerm cData1542 cData4 :=
  (.add cData24606 cData24612)

def cData24614 : TypedTerm cData1542 cData4 :=
  (.add cData24606 cData24613)

def cData24615 : TypedTerm cData1542 cData4 :=
  (.mul cData24614 cData11448)

def cData24616 : TypedTerm cData1542 cData4 :=
  (.mul cData11448 cData24608)

def cData24617 : TypedTerm cData1542 cData4 :=
  (.mul cData24601 cData11461)

def cData24618 : TypedTerm cData1542 cData4 :=
  (.neg cData24617)

def cData24619 : TypedTerm cData1542 cData4 :=
  (.add cData24616 cData24618)

def cData24620 : TypedTerm cData1542 cData4 :=
  (.mul cData24619 cData11457)

def cData24621 : TypedTerm cData1542 cData4 :=
  (.add cData24615 cData24620)

def cData24622 : TypedTerm cData1542 cData4 :=
  (.mul cData11457 cData24602)

def cData24623 : TypedTerm cData1542 cData4 :=
  (.mul cData24607 cData11453)

def cData24624 : TypedTerm cData1542 cData4 :=
  (.neg cData24623)

def cData24625 : TypedTerm cData1542 cData4 :=
  (.add cData24622 cData24624)

def cData24626 : TypedTerm cData1542 cData4 :=
  (.mul cData24625 cData11448)

def cData24627 : TypedTerm cData1542 cData4 :=
  (.add cData24612 cData24613)

def cData24628 : TypedTerm cData1542 cData4 :=
  (.mul cData24627 cData11457)

def cData24629 : TypedTerm cData1542 cData4 :=
  (.add cData24626 cData24628)

def cData24630 : TypedTerm cData1542 cData5 :=
  (.pair cData24621 cData24629)

def cData24631 : TypedTerm cData11484 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData24632 : TypedTerm cData11484 cData4 :=
  (.fst cData24631)

def cData24633 : TypedTerm cData11484 cData4 :=
  (.star cData24632)

def cData24634 : TypedTerm cData11484 cData4 :=
  (.mul cData11492 cData24633)

def cData24635 : TypedTerm cData11484 cData4 :=
  (.mul cData24632 cData11497)

def cData24636 : TypedTerm cData11484 cData4 :=
  (.neg cData24635)

def cData24637 : TypedTerm cData11484 cData4 :=
  (.add cData24634 cData24636)

def cData24638 : TypedTerm cData11484 cData4 :=
  (.snd cData24631)

def cData24639 : TypedTerm cData11484 cData4 :=
  (.star cData24638)

def cData24640 : TypedTerm cData11484 cData4 :=
  (.mul cData11501 cData24639)

def cData24641 : TypedTerm cData11484 cData4 :=
  (.mul cData24638 cData11505)

def cData24642 : TypedTerm cData11484 cData4 :=
  (.neg cData24641)

def cData24643 : TypedTerm cData11484 cData4 :=
  (.add cData24640 cData24642)

def cData24644 : TypedTerm cData11484 cData4 :=
  (.add cData24637 cData24643)

def cData24645 : TypedTerm cData11484 cData4 :=
  (.add cData24637 cData24644)

def cData24646 : TypedTerm cData11484 cData4 :=
  (.star cData24645)

def cData24647 : TypedTerm cData11484 cData4 :=
  (.mul cData24646 cData11513)

def cData24648 : TypedTerm cData11484 cData4 :=
  (.mul cData11501 cData24633)

def cData24649 : TypedTerm cData11484 cData4 :=
  (.mul cData24638 cData11497)

def cData24650 : TypedTerm cData11484 cData4 :=
  (.neg cData24649)

def cData24651 : TypedTerm cData11484 cData4 :=
  (.add cData24648 cData24650)

def cData24652 : TypedTerm cData11484 cData4 :=
  (.star cData24651)

def cData24653 : TypedTerm cData11484 cData4 :=
  (.mul cData24652 cData11520)

def cData24654 : TypedTerm cData11484 cData4 :=
  (.add cData24647 cData24653)

def cData24655 : TypedTerm cData11484 cData4 :=
  (.mul cData11492 cData24639)

def cData24656 : TypedTerm cData11484 cData4 :=
  (.mul cData24632 cData11505)

def cData24657 : TypedTerm cData11484 cData4 :=
  (.neg cData24656)

def cData24658 : TypedTerm cData11484 cData4 :=
  (.add cData24655 cData24657)

def cData24659 : TypedTerm cData11484 cData4 :=
  (.star cData24658)

def cData24660 : TypedTerm cData11484 cData4 :=
  (.mul cData24659 cData11513)

def cData24661 : TypedTerm cData11484 cData4 :=
  (.add cData24643 cData24644)

def cData24662 : TypedTerm cData11484 cData4 :=
  (.star cData24661)

def cData24663 : TypedTerm cData11484 cData4 :=
  (.mul cData24662 cData11520)

def cData24664 : TypedTerm cData11484 cData4 :=
  (.add cData24660 cData24663)

def cData24665 : TypedTerm cData11484 cData5 :=
  (.pair cData24654 cData24664)

def cData24666 : TypedTerm cData11484 cData4 :=
  (.app cData11490 cData24665)

def cData24667 : TypedTerm cData11483 cData6 :=
  (.lam cData24666)

def cData24668 : TypedTerm cData1542 cData9 :=
  (.lam cData24667)

def cData24669 : TypedTerm cData1542 cData10 :=
  (.pair cData24630 cData24668)

def cData24670 : TypedTerm cData1542 cData11 :=
  (.pair cData11446 cData24669)

def cData24671 : TypedTerm cData1542 cData12 :=
  (.pair cData24599 cData24670)

def cData24672 : TypedTerm cData1542 cData105 :=
  (.pair cData24599 cData24671)

def cData24673 : TypedTerm cData1542 cData12 :=
  (.snd cData24672)

def cData24674 : TypedTerm cData1542 cData11 :=
  (.snd cData24673)

def cData24675 : TypedTerm cData1542 cData10 :=
  (.snd cData24674)

def cData24676 : TypedTerm cData1542 cData9 :=
  (.snd cData24675)

def cData24677 : TypedTerm cData1542 cData6 :=
  (.app cData24676 cData1547)

def cData24678 : TypedFormula cData1542 :=
  (.eq cData24677 cData1578)

def cData24679 : TypedFormula cData1541 :=
  (.ex cData16 cData24678)

def cData24680 : TypedFormula cData1375 :=
  (.all cData8 cData24679)

def cData24681 : TypedTerm cData1376 cData4 :=
  (.mul cData2650 cData1382)

def cData24682 : TypedTerm cData1376 cData4 :=
  (.mul cData2658 cData1386)

def cData24683 : TypedTerm cData1376 cData4 :=
  (.add cData24681 cData24682)

def cData24684 : TypedTerm cData1376 cData4 :=
  .zero

def cData24685 : TypedFormula cData1376 :=
  (.eq cData24683 cData24684)

def cData24686 : TypedTerm cData1376 cData4 :=
  (.mul cData2645 cData1386)

def cData24687 : TypedTerm cData1376 cData4 :=
  (.mul cData2654 cData1382)

def cData24688 : TypedTerm cData1376 cData4 :=
  (.neg cData24687)

def cData24689 : TypedTerm cData1376 cData4 :=
  (.add cData24686 cData24688)

def cData24690 : TypedTerm cData1376 cData4 :=
  (.fst cData2642)

def cData24691 : TypedFormula cData1376 :=
  (.eq cData24689 cData24690)

def cData24692 : TypedFormula cData1376 :=
  (.conj cData24685 cData24691)

def cData24693 : List Ty :=
  [cData5, cData5, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24694 : TypedTerm cData24693 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData24695 : TypedTerm cData24693 cData7 :=
  (.fst cData24694)

def cData24696 : TypedTerm cData24693 cData11 :=
  (.snd cData24694)

def cData24697 : TypedTerm cData24693 cData10 :=
  (.snd cData24696)

def cData24698 : TypedTerm cData24693 cData5 :=
  (.fst cData24697)

def cData24699 : TypedTerm cData24693 cData4 :=
  (.fst cData24698)

def cData24700 : TypedTerm cData24693 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData24701 : TypedTerm cData24693 cData4 :=
  (.fst cData24700)

def cData24702 : TypedTerm cData24693 cData4 :=
  (.star cData24701)

def cData24703 : TypedTerm cData24693 cData4 :=
  (.mul cData24699 cData24702)

def cData24704 : TypedTerm cData24693 cData4 :=
  (.star cData24699)

def cData24705 : TypedTerm cData24693 cData4 :=
  (.mul cData24701 cData24704)

def cData24706 : TypedTerm cData24693 cData4 :=
  (.neg cData24705)

def cData24707 : TypedTerm cData24693 cData4 :=
  (.add cData24703 cData24706)

def cData24708 : TypedTerm cData24693 cData4 :=
  (.snd cData24698)

def cData24709 : TypedTerm cData24693 cData4 :=
  (.snd cData24700)

def cData24710 : TypedTerm cData24693 cData4 :=
  (.star cData24709)

def cData24711 : TypedTerm cData24693 cData4 :=
  (.mul cData24708 cData24710)

def cData24712 : TypedTerm cData24693 cData4 :=
  (.star cData24708)

def cData24713 : TypedTerm cData24693 cData4 :=
  (.mul cData24709 cData24712)

def cData24714 : TypedTerm cData24693 cData4 :=
  (.neg cData24713)

def cData24715 : TypedTerm cData24693 cData4 :=
  (.add cData24711 cData24714)

def cData24716 : TypedTerm cData24693 cData4 :=
  (.add cData24707 cData24715)

def cData24717 : TypedTerm cData24693 cData4 :=
  (.add cData24707 cData24716)

def cData24718 : TypedTerm cData24693 cData5 :=
  (.bound (.succ .zero))

def cData24719 : TypedTerm cData24693 cData4 :=
  (.fst cData24718)

def cData24720 : TypedTerm cData24693 cData4 :=
  (.mul cData24717 cData24719)

def cData24721 : TypedTerm cData24693 cData4 :=
  (.mul cData24699 cData24710)

def cData24722 : TypedTerm cData24693 cData4 :=
  (.mul cData24701 cData24712)

def cData24723 : TypedTerm cData24693 cData4 :=
  (.neg cData24722)

def cData24724 : TypedTerm cData24693 cData4 :=
  (.add cData24721 cData24723)

def cData24725 : TypedTerm cData24693 cData4 :=
  (.snd cData24718)

def cData24726 : TypedTerm cData24693 cData4 :=
  (.mul cData24724 cData24725)

def cData24727 : TypedTerm cData24693 cData4 :=
  (.add cData24720 cData24726)

def cData24728 : TypedTerm cData24693 cData4 :=
  (.mul cData24708 cData24702)

def cData24729 : TypedTerm cData24693 cData4 :=
  (.mul cData24709 cData24704)

def cData24730 : TypedTerm cData24693 cData4 :=
  (.neg cData24729)

def cData24731 : TypedTerm cData24693 cData4 :=
  (.add cData24728 cData24730)

def cData24732 : TypedTerm cData24693 cData4 :=
  (.mul cData24731 cData24719)

def cData24733 : TypedTerm cData24693 cData4 :=
  (.add cData24715 cData24716)

def cData24734 : TypedTerm cData24693 cData4 :=
  (.mul cData24733 cData24725)

def cData24735 : TypedTerm cData24693 cData4 :=
  (.add cData24732 cData24734)

def cData24736 : TypedTerm cData24693 cData5 :=
  (.pair cData24727 cData24735)

def cData24737 : TypedTerm cData24693 cData6 :=
  (.app cData24695 cData24736)

def cData24738 : TypedTerm cData24693 cData5 :=
  (.bound .zero)

def cData24739 : TypedTerm cData24693 cData4 :=
  (.fst cData24738)

def cData24740 : TypedTerm cData24693 cData4 :=
  (.mul cData24717 cData24739)

def cData24741 : TypedTerm cData24693 cData4 :=
  (.snd cData24738)

def cData24742 : TypedTerm cData24693 cData4 :=
  (.mul cData24724 cData24741)

def cData24743 : TypedTerm cData24693 cData4 :=
  (.add cData24740 cData24742)

def cData24744 : TypedTerm cData24693 cData4 :=
  (.mul cData24731 cData24739)

def cData24745 : TypedTerm cData24693 cData4 :=
  (.mul cData24733 cData24741)

def cData24746 : TypedTerm cData24693 cData4 :=
  (.add cData24744 cData24745)

def cData24747 : TypedTerm cData24693 cData5 :=
  (.pair cData24743 cData24746)

def cData24748 : TypedTerm cData24693 cData4 :=
  (.app cData24737 cData24747)

def cData24749 : TypedTerm cData1445 cData6 :=
  (.lam cData24748)

def cData24750 : TypedTerm cData1376 cData7 :=
  (.lam cData24749)

def cData24751 : TypedTerm cData1376 cData4 :=
  (.star cData1380)

def cData24752 : TypedTerm cData1376 cData4 :=
  (.mul cData2645 cData24751)

def cData24753 : TypedTerm cData1376 cData4 :=
  (.mul cData1380 cData2650)

def cData24754 : TypedTerm cData1376 cData4 :=
  (.neg cData24753)

def cData24755 : TypedTerm cData1376 cData4 :=
  (.add cData24752 cData24754)

def cData24756 : TypedTerm cData1376 cData4 :=
  (.star cData1385)

def cData24757 : TypedTerm cData1376 cData4 :=
  (.mul cData2654 cData24756)

def cData24758 : TypedTerm cData1376 cData4 :=
  (.mul cData1385 cData2658)

def cData24759 : TypedTerm cData1376 cData4 :=
  (.neg cData24758)

def cData24760 : TypedTerm cData1376 cData4 :=
  (.add cData24757 cData24759)

def cData24761 : TypedTerm cData1376 cData4 :=
  (.add cData24755 cData24760)

def cData24762 : TypedTerm cData1376 cData4 :=
  (.add cData24755 cData24761)

def cData24763 : TypedTerm cData1376 cData4 :=
  (.mul cData24762 cData2645)

def cData24764 : TypedTerm cData1376 cData4 :=
  (.mul cData2645 cData24756)

def cData24765 : TypedTerm cData1376 cData4 :=
  (.mul cData1380 cData2658)

def cData24766 : TypedTerm cData1376 cData4 :=
  (.neg cData24765)

def cData24767 : TypedTerm cData1376 cData4 :=
  (.add cData24764 cData24766)

def cData24768 : TypedTerm cData1376 cData4 :=
  (.mul cData24767 cData2654)

def cData24769 : TypedTerm cData1376 cData4 :=
  (.add cData24763 cData24768)

def cData24770 : TypedTerm cData1376 cData4 :=
  (.mul cData2654 cData24751)

def cData24771 : TypedTerm cData1376 cData4 :=
  (.mul cData1385 cData2650)

def cData24772 : TypedTerm cData1376 cData4 :=
  (.neg cData24771)

def cData24773 : TypedTerm cData1376 cData4 :=
  (.add cData24770 cData24772)

def cData24774 : TypedTerm cData1376 cData4 :=
  (.mul cData24773 cData2645)

def cData24775 : TypedTerm cData1376 cData4 :=
  (.add cData24760 cData24761)

def cData24776 : TypedTerm cData1376 cData4 :=
  (.mul cData24775 cData2654)

def cData24777 : TypedTerm cData1376 cData4 :=
  (.add cData24774 cData24776)

def cData24778 : TypedTerm cData1376 cData5 :=
  (.pair cData24769 cData24777)

def cData24779 : List Ty :=
  [cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24780 : List Ty :=
  [cData5, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24781 : TypedTerm cData24780 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData24782 : TypedTerm cData24780 cData11 :=
  (.snd cData24781)

def cData24783 : TypedTerm cData24780 cData10 :=
  (.snd cData24782)

def cData24784 : TypedTerm cData24780 cData9 :=
  (.snd cData24783)

def cData24785 : TypedTerm cData24780 cData8 :=
  (.bound (.succ .zero))

def cData24786 : TypedTerm cData24780 cData6 :=
  (.app cData24784 cData24785)

def cData24787 : TypedTerm cData24780 cData5 :=
  (.fst cData24783)

def cData24788 : TypedTerm cData24780 cData4 :=
  (.fst cData24787)

def cData24789 : TypedTerm cData24780 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData24790 : TypedTerm cData24780 cData4 :=
  (.fst cData24789)

def cData24791 : TypedTerm cData24780 cData4 :=
  (.star cData24790)

def cData24792 : TypedTerm cData24780 cData4 :=
  (.mul cData24788 cData24791)

def cData24793 : TypedTerm cData24780 cData4 :=
  (.star cData24788)

def cData24794 : TypedTerm cData24780 cData4 :=
  (.mul cData24790 cData24793)

def cData24795 : TypedTerm cData24780 cData4 :=
  (.neg cData24794)

def cData24796 : TypedTerm cData24780 cData4 :=
  (.add cData24792 cData24795)

def cData24797 : TypedTerm cData24780 cData4 :=
  (.snd cData24787)

def cData24798 : TypedTerm cData24780 cData4 :=
  (.snd cData24789)

def cData24799 : TypedTerm cData24780 cData4 :=
  (.star cData24798)

def cData24800 : TypedTerm cData24780 cData4 :=
  (.mul cData24797 cData24799)

def cData24801 : TypedTerm cData24780 cData4 :=
  (.star cData24797)

def cData24802 : TypedTerm cData24780 cData4 :=
  (.mul cData24798 cData24801)

def cData24803 : TypedTerm cData24780 cData4 :=
  (.neg cData24802)

def cData24804 : TypedTerm cData24780 cData4 :=
  (.add cData24800 cData24803)

def cData24805 : TypedTerm cData24780 cData4 :=
  (.add cData24796 cData24804)

def cData24806 : TypedTerm cData24780 cData4 :=
  (.add cData24796 cData24805)

def cData24807 : TypedTerm cData24780 cData4 :=
  (.star cData24806)

def cData24808 : TypedTerm cData24780 cData5 :=
  (.bound .zero)

def cData24809 : TypedTerm cData24780 cData4 :=
  (.fst cData24808)

def cData24810 : TypedTerm cData24780 cData4 :=
  (.mul cData24807 cData24809)

def cData24811 : TypedTerm cData24780 cData4 :=
  (.mul cData24797 cData24791)

def cData24812 : TypedTerm cData24780 cData4 :=
  (.mul cData24798 cData24793)

def cData24813 : TypedTerm cData24780 cData4 :=
  (.neg cData24812)

def cData24814 : TypedTerm cData24780 cData4 :=
  (.add cData24811 cData24813)

def cData24815 : TypedTerm cData24780 cData4 :=
  (.star cData24814)

def cData24816 : TypedTerm cData24780 cData4 :=
  (.snd cData24808)

def cData24817 : TypedTerm cData24780 cData4 :=
  (.mul cData24815 cData24816)

def cData24818 : TypedTerm cData24780 cData4 :=
  (.add cData24810 cData24817)

def cData24819 : TypedTerm cData24780 cData4 :=
  (.mul cData24788 cData24799)

def cData24820 : TypedTerm cData24780 cData4 :=
  (.mul cData24790 cData24801)

def cData24821 : TypedTerm cData24780 cData4 :=
  (.neg cData24820)

def cData24822 : TypedTerm cData24780 cData4 :=
  (.add cData24819 cData24821)

def cData24823 : TypedTerm cData24780 cData4 :=
  (.star cData24822)

def cData24824 : TypedTerm cData24780 cData4 :=
  (.mul cData24823 cData24809)

def cData24825 : TypedTerm cData24780 cData4 :=
  (.add cData24804 cData24805)

def cData24826 : TypedTerm cData24780 cData4 :=
  (.star cData24825)

def cData24827 : TypedTerm cData24780 cData4 :=
  (.mul cData24826 cData24816)

def cData24828 : TypedTerm cData24780 cData4 :=
  (.add cData24824 cData24827)

def cData24829 : TypedTerm cData24780 cData5 :=
  (.pair cData24818 cData24828)

def cData24830 : TypedTerm cData24780 cData4 :=
  (.app cData24786 cData24829)

def cData24831 : TypedTerm cData24779 cData6 :=
  (.lam cData24830)

def cData24832 : TypedTerm cData1376 cData9 :=
  (.lam cData24831)

def cData24833 : TypedTerm cData1376 cData10 :=
  (.pair cData24778 cData24832)

def cData24834 : TypedTerm cData1376 cData11 :=
  (.pair cData24690 cData24833)

def cData24835 : TypedTerm cData1376 cData12 :=
  (.pair cData24750 cData24834)

def cData24836 : TypedTerm cData1376 cData105 :=
  (.pair cData24750 cData24835)

def cData24837 : TypedTerm cData1376 cData7 :=
  (.fst cData24836)

def cData24838 : TypedTerm cData24693 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData24839 : TypedTerm cData24693 cData4 :=
  (.fst cData24838)

def cData24840 : TypedTerm cData24693 cData4 :=
  (.star cData24839)

def cData24841 : TypedTerm cData24693 cData4 :=
  (.mul cData24699 cData24840)

def cData24842 : TypedTerm cData24693 cData4 :=
  (.mul cData24839 cData24704)

def cData24843 : TypedTerm cData24693 cData4 :=
  (.neg cData24842)

def cData24844 : TypedTerm cData24693 cData4 :=
  (.add cData24841 cData24843)

def cData24845 : TypedTerm cData24693 cData4 :=
  (.snd cData24838)

def cData24846 : TypedTerm cData24693 cData4 :=
  (.star cData24845)

def cData24847 : TypedTerm cData24693 cData4 :=
  (.mul cData24708 cData24846)

def cData24848 : TypedTerm cData24693 cData4 :=
  (.mul cData24845 cData24712)

def cData24849 : TypedTerm cData24693 cData4 :=
  (.neg cData24848)

def cData24850 : TypedTerm cData24693 cData4 :=
  (.add cData24847 cData24849)

def cData24851 : TypedTerm cData24693 cData4 :=
  (.add cData24844 cData24850)

def cData24852 : TypedTerm cData24693 cData4 :=
  (.add cData24844 cData24851)

def cData24853 : TypedTerm cData24693 cData4 :=
  (.mul cData24852 cData24719)

def cData24854 : TypedTerm cData24693 cData4 :=
  (.mul cData24699 cData24846)

def cData24855 : TypedTerm cData24693 cData4 :=
  (.mul cData24839 cData24712)

def cData24856 : TypedTerm cData24693 cData4 :=
  (.neg cData24855)

def cData24857 : TypedTerm cData24693 cData4 :=
  (.add cData24854 cData24856)

def cData24858 : TypedTerm cData24693 cData4 :=
  (.mul cData24857 cData24725)

def cData24859 : TypedTerm cData24693 cData4 :=
  (.add cData24853 cData24858)

def cData24860 : TypedTerm cData24693 cData4 :=
  (.mul cData24708 cData24840)

def cData24861 : TypedTerm cData24693 cData4 :=
  (.mul cData24845 cData24704)

def cData24862 : TypedTerm cData24693 cData4 :=
  (.neg cData24861)

def cData24863 : TypedTerm cData24693 cData4 :=
  (.add cData24860 cData24862)

def cData24864 : TypedTerm cData24693 cData4 :=
  (.mul cData24863 cData24719)

def cData24865 : TypedTerm cData24693 cData4 :=
  (.add cData24850 cData24851)

def cData24866 : TypedTerm cData24693 cData4 :=
  (.mul cData24865 cData24725)

def cData24867 : TypedTerm cData24693 cData4 :=
  (.add cData24864 cData24866)

def cData24868 : TypedTerm cData24693 cData5 :=
  (.pair cData24859 cData24867)

def cData24869 : TypedTerm cData24693 cData6 :=
  (.app cData24695 cData24868)

def cData24870 : TypedTerm cData24693 cData4 :=
  (.mul cData24852 cData24739)

def cData24871 : TypedTerm cData24693 cData4 :=
  (.mul cData24857 cData24741)

def cData24872 : TypedTerm cData24693 cData4 :=
  (.add cData24870 cData24871)

def cData24873 : TypedTerm cData24693 cData4 :=
  (.mul cData24863 cData24739)

def cData24874 : TypedTerm cData24693 cData4 :=
  (.mul cData24865 cData24741)

def cData24875 : TypedTerm cData24693 cData4 :=
  (.add cData24873 cData24874)

def cData24876 : TypedTerm cData24693 cData5 :=
  (.pair cData24872 cData24875)

def cData24877 : TypedTerm cData24693 cData4 :=
  (.app cData24869 cData24876)

def cData24878 : TypedTerm cData1445 cData6 :=
  (.lam cData24877)

def cData24879 : TypedTerm cData1376 cData7 :=
  (.lam cData24878)

def cData24880 : TypedFormula cData1376 :=
  (.eq cData24837 cData24879)

def cData24881 : TypedTerm cData1376 cData12 :=
  (.snd cData24836)

def cData24882 : TypedTerm cData1376 cData7 :=
  (.fst cData24881)

def cData24883 : TypedFormula cData1376 :=
  (.eq cData24882 cData24837)

def cData24884 : TypedTerm cData1376 cData11 :=
  (.snd cData24881)

def cData24885 : TypedTerm cData1376 cData4 :=
  (.fst cData24884)

def cData24886 : TypedFormula cData1376 :=
  (.eq cData24885 cData24690)

def cData24887 : TypedTerm cData1376 cData10 :=
  (.snd cData24884)

def cData24888 : TypedTerm cData1376 cData5 :=
  (.fst cData24887)

def cData24889 : TypedTerm cData1376 cData4 :=
  (.mul cData2645 cData1383)

def cData24890 : TypedTerm cData1376 cData4 :=
  (.mul cData1382 cData2650)

def cData24891 : TypedTerm cData1376 cData4 :=
  (.neg cData24890)

def cData24892 : TypedTerm cData1376 cData4 :=
  (.add cData24889 cData24891)

def cData24893 : TypedTerm cData1376 cData4 :=
  (.mul cData2654 cData1387)

def cData24894 : TypedTerm cData1376 cData4 :=
  (.mul cData1386 cData2658)

def cData24895 : TypedTerm cData1376 cData4 :=
  (.neg cData24894)

def cData24896 : TypedTerm cData1376 cData4 :=
  (.add cData24893 cData24895)

def cData24897 : TypedTerm cData1376 cData4 :=
  (.add cData24892 cData24896)

def cData24898 : TypedTerm cData1376 cData4 :=
  (.add cData24892 cData24897)

def cData24899 : TypedTerm cData1376 cData4 :=
  (.mul cData24898 cData2645)

def cData24900 : TypedTerm cData1376 cData4 :=
  (.mul cData2645 cData1387)

def cData24901 : TypedTerm cData1376 cData4 :=
  (.mul cData1382 cData2658)

def cData24902 : TypedTerm cData1376 cData4 :=
  (.neg cData24901)

def cData24903 : TypedTerm cData1376 cData4 :=
  (.add cData24900 cData24902)

def cData24904 : TypedTerm cData1376 cData4 :=
  (.mul cData24903 cData2654)

def cData24905 : TypedTerm cData1376 cData4 :=
  (.add cData24899 cData24904)

def cData24906 : TypedTerm cData1376 cData4 :=
  (.mul cData2654 cData1383)

def cData24907 : TypedTerm cData1376 cData4 :=
  (.mul cData1386 cData2650)

def cData24908 : TypedTerm cData1376 cData4 :=
  (.neg cData24907)

def cData24909 : TypedTerm cData1376 cData4 :=
  (.add cData24906 cData24908)

def cData24910 : TypedTerm cData1376 cData4 :=
  (.mul cData24909 cData2645)

def cData24911 : TypedTerm cData1376 cData4 :=
  (.add cData24896 cData24897)

def cData24912 : TypedTerm cData1376 cData4 :=
  (.mul cData24911 cData2654)

def cData24913 : TypedTerm cData1376 cData4 :=
  (.add cData24910 cData24912)

def cData24914 : TypedTerm cData1376 cData5 :=
  (.pair cData24905 cData24913)

def cData24915 : TypedFormula cData1376 :=
  (.eq cData24888 cData24914)

def cData24916 : List Ty :=
  [cData16, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24917 : TypedTerm cData24916 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData24918 : TypedTerm cData24916 cData11 :=
  (.snd cData24917)

def cData24919 : TypedTerm cData24916 cData10 :=
  (.snd cData24918)

def cData24920 : TypedTerm cData24916 cData9 :=
  (.snd cData24919)

def cData24921 : TypedTerm cData24916 cData8 :=
  (.bound (.succ .zero))

def cData24922 : TypedTerm cData24916 cData6 :=
  (.app cData24920 cData24921)

def cData24923 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24924 : TypedTerm cData24923 cData16 :=
  (.bound (.succ .zero))

def cData24925 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24926 : TypedTerm cData24925 cData15 :=
  (.bound .zero)

def cData24927 : TypedTerm cData24925 cData4 :=
  (.fst cData24926)

def cData24928 : TypedTerm cData24925 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData24929 : TypedTerm cData24925 cData4 :=
  .one

def cData24930 : TypedTerm cData24925 cData5 :=
  (.bound (.succ .zero))

def cData24931 : TypedTerm cData24925 cData4 :=
  (.fst cData24930)

def cData24932 : TypedTerm cData24925 cData5 :=
  (.snd cData24926)

def cData24933 : TypedTerm cData24925 cData4 :=
  (.fst cData24932)

def cData24934 : TypedTerm cData24925 cData4 :=
  (.star cData24933)

def cData24935 : TypedTerm cData24925 cData4 :=
  (.mul cData24931 cData24934)

def cData24936 : TypedTerm cData24925 cData4 :=
  (.snd cData24930)

def cData24937 : TypedTerm cData24925 cData4 :=
  (.snd cData24932)

def cData24938 : TypedTerm cData24925 cData4 :=
  (.star cData24937)

def cData24939 : TypedTerm cData24925 cData4 :=
  (.mul cData24936 cData24938)

def cData24940 : TypedTerm cData24925 cData4 :=
  (.add cData24935 cData24939)

def cData24941 : TypedTerm cData24925 cData4 :=
  (.add cData24929 cData24940)

def cData24942 : TypedTerm cData24925 cData4 :=
  (.mul cData24941 cData24941)

def cData24943 : TypedTerm cData24925 cData4 :=
  (.mul cData24942 cData24941)

def cData24944 : TypedTerm cData24925 cData4 :=
  (.neg cData24940)

def cData24945 : TypedTerm cData24925 cData4 :=
  (.add cData24929 cData24944)

def cData24946 : TypedTerm cData24925 cData4 :=
  (.mul cData24945 cData24945)

def cData24947 : TypedTerm cData24925 cData4 :=
  (.mul cData24946 cData24945)

def cData24948 : TypedTerm cData24925 cData4 :=
  (.inv cData24947)

def cData24949 : TypedTerm cData24925 cData4 :=
  (.ite cData24928 cData24943 cData24948)

def cData24950 : TypedTerm cData24925 cData4 :=
  (.mul cData24927 cData24949)

def cData24951 : TypedTerm cData24923 cData4 :=
  (.sum cData24924 cData24950)

def cData24952 : TypedTerm cData24916 cData6 :=
  (.lam cData24951)

def cData24953 : TypedFormula cData24916 :=
  (.eq cData24922 cData24952)

def cData24954 : List Ty :=
  [cData5, cData5, cData16, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData24955 : TypedTerm cData24954 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData24956 : TypedTerm cData24954 cData7 :=
  (.fst cData24955)

def cData24957 : TypedTerm cData24954 cData11 :=
  (.snd cData24955)

def cData24958 : TypedTerm cData24954 cData10 :=
  (.snd cData24957)

def cData24959 : TypedTerm cData24954 cData5 :=
  (.fst cData24958)

def cData24960 : TypedTerm cData24954 cData4 :=
  (.fst cData24959)

def cData24961 : TypedTerm cData24954 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData24962 : TypedTerm cData24954 cData4 :=
  (.fst cData24961)

def cData24963 : TypedTerm cData24954 cData4 :=
  (.star cData24962)

def cData24964 : TypedTerm cData24954 cData4 :=
  (.mul cData24960 cData24963)

def cData24965 : TypedTerm cData24954 cData4 :=
  (.star cData24960)

def cData24966 : TypedTerm cData24954 cData4 :=
  (.mul cData24962 cData24965)

def cData24967 : TypedTerm cData24954 cData4 :=
  (.neg cData24966)

def cData24968 : TypedTerm cData24954 cData4 :=
  (.add cData24964 cData24967)

def cData24969 : TypedTerm cData24954 cData4 :=
  (.snd cData24959)

def cData24970 : TypedTerm cData24954 cData4 :=
  (.snd cData24961)

def cData24971 : TypedTerm cData24954 cData4 :=
  (.star cData24970)

def cData24972 : TypedTerm cData24954 cData4 :=
  (.mul cData24969 cData24971)

def cData24973 : TypedTerm cData24954 cData4 :=
  (.star cData24969)

def cData24974 : TypedTerm cData24954 cData4 :=
  (.mul cData24970 cData24973)

def cData24975 : TypedTerm cData24954 cData4 :=
  (.neg cData24974)

def cData24976 : TypedTerm cData24954 cData4 :=
  (.add cData24972 cData24975)

def cData24977 : TypedTerm cData24954 cData4 :=
  (.add cData24968 cData24976)

def cData24978 : TypedTerm cData24954 cData4 :=
  (.add cData24968 cData24977)

def cData24979 : TypedTerm cData24954 cData5 :=
  (.bound (.succ .zero))

def cData24980 : TypedTerm cData24954 cData4 :=
  (.fst cData24979)

def cData24981 : TypedTerm cData24954 cData4 :=
  (.mul cData24978 cData24980)

def cData24982 : TypedTerm cData24954 cData4 :=
  (.mul cData24960 cData24971)

def cData24983 : TypedTerm cData24954 cData4 :=
  (.mul cData24962 cData24973)

def cData24984 : TypedTerm cData24954 cData4 :=
  (.neg cData24983)

def cData24985 : TypedTerm cData24954 cData4 :=
  (.add cData24982 cData24984)

def cData24986 : TypedTerm cData24954 cData4 :=
  (.snd cData24979)

def cData24987 : TypedTerm cData24954 cData4 :=
  (.mul cData24985 cData24986)

def cData24988 : TypedTerm cData24954 cData4 :=
  (.add cData24981 cData24987)

def cData24989 : TypedTerm cData24954 cData4 :=
  (.mul cData24969 cData24963)

def cData24990 : TypedTerm cData24954 cData4 :=
  (.mul cData24970 cData24965)

def cData24991 : TypedTerm cData24954 cData4 :=
  (.neg cData24990)

def cData24992 : TypedTerm cData24954 cData4 :=
  (.add cData24989 cData24991)

def cData24993 : TypedTerm cData24954 cData4 :=
  (.mul cData24992 cData24980)

def cData24994 : TypedTerm cData24954 cData4 :=
  (.add cData24976 cData24977)

def cData24995 : TypedTerm cData24954 cData4 :=
  (.mul cData24994 cData24986)

def cData24996 : TypedTerm cData24954 cData4 :=
  (.add cData24993 cData24995)

def cData24997 : TypedTerm cData24954 cData5 :=
  (.pair cData24988 cData24996)

def cData24998 : TypedTerm cData24954 cData6 :=
  (.app cData24956 cData24997)

def cData24999 : TypedTerm cData24954 cData5 :=
  (.bound .zero)

def cData25000 : TypedTerm cData24954 cData4 :=
  (.fst cData24999)

def cData25001 : TypedTerm cData24954 cData4 :=
  (.mul cData24978 cData25000)

def cData25002 : TypedTerm cData24954 cData4 :=
  (.snd cData24999)

def cData25003 : TypedTerm cData24954 cData4 :=
  (.mul cData24985 cData25002)

def cData25004 : TypedTerm cData24954 cData4 :=
  (.add cData25001 cData25003)

def cData25005 : TypedTerm cData24954 cData4 :=
  (.mul cData24992 cData25000)

def cData25006 : TypedTerm cData24954 cData4 :=
  (.mul cData24994 cData25002)

def cData25007 : TypedTerm cData24954 cData4 :=
  (.add cData25005 cData25006)

def cData25008 : TypedTerm cData24954 cData5 :=
  (.pair cData25004 cData25007)

def cData25009 : TypedTerm cData24954 cData4 :=
  (.app cData24998 cData25008)

def cData25010 : TypedTerm cData24923 cData6 :=
  (.lam cData25009)

def cData25011 : TypedTerm cData24916 cData7 :=
  (.lam cData25010)

def cData25012 : TypedTerm cData24916 cData4 :=
  (.fst cData24918)

def cData25013 : TypedTerm cData24916 cData5 :=
  (.fst cData24919)

def cData25014 : TypedTerm cData24916 cData4 :=
  (.fst cData25013)

def cData25015 : TypedTerm cData24916 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData25016 : TypedTerm cData24916 cData4 :=
  (.fst cData25015)

def cData25017 : TypedTerm cData24916 cData4 :=
  (.star cData25016)

def cData25018 : TypedTerm cData24916 cData4 :=
  (.mul cData25014 cData25017)

def cData25019 : TypedTerm cData24916 cData4 :=
  (.star cData25014)

def cData25020 : TypedTerm cData24916 cData4 :=
  (.mul cData25016 cData25019)

def cData25021 : TypedTerm cData24916 cData4 :=
  (.neg cData25020)

def cData25022 : TypedTerm cData24916 cData4 :=
  (.add cData25018 cData25021)

def cData25023 : TypedTerm cData24916 cData4 :=
  (.snd cData25013)

def cData25024 : TypedTerm cData24916 cData4 :=
  (.snd cData25015)

def cData25025 : TypedTerm cData24916 cData4 :=
  (.star cData25024)

def cData25026 : TypedTerm cData24916 cData4 :=
  (.mul cData25023 cData25025)

def cData25027 : TypedTerm cData24916 cData4 :=
  (.star cData25023)

def cData25028 : TypedTerm cData24916 cData4 :=
  (.mul cData25024 cData25027)

def cData25029 : TypedTerm cData24916 cData4 :=
  (.neg cData25028)

def cData25030 : TypedTerm cData24916 cData4 :=
  (.add cData25026 cData25029)

def cData25031 : TypedTerm cData24916 cData4 :=
  (.add cData25022 cData25030)

def cData25032 : TypedTerm cData24916 cData4 :=
  (.add cData25022 cData25031)

def cData25033 : TypedTerm cData24916 cData4 :=
  (.mul cData25032 cData25014)

def cData25034 : TypedTerm cData24916 cData4 :=
  (.mul cData25014 cData25025)

def cData25035 : TypedTerm cData24916 cData4 :=
  (.mul cData25016 cData25027)

def cData25036 : TypedTerm cData24916 cData4 :=
  (.neg cData25035)

def cData25037 : TypedTerm cData24916 cData4 :=
  (.add cData25034 cData25036)

def cData25038 : TypedTerm cData24916 cData4 :=
  (.mul cData25037 cData25023)

def cData25039 : TypedTerm cData24916 cData4 :=
  (.add cData25033 cData25038)

def cData25040 : TypedTerm cData24916 cData4 :=
  (.mul cData25023 cData25017)

def cData25041 : TypedTerm cData24916 cData4 :=
  (.mul cData25024 cData25019)

def cData25042 : TypedTerm cData24916 cData4 :=
  (.neg cData25041)

def cData25043 : TypedTerm cData24916 cData4 :=
  (.add cData25040 cData25042)

def cData25044 : TypedTerm cData24916 cData4 :=
  (.mul cData25043 cData25014)

def cData25045 : TypedTerm cData24916 cData4 :=
  (.add cData25030 cData25031)

def cData25046 : TypedTerm cData24916 cData4 :=
  (.mul cData25045 cData25023)

def cData25047 : TypedTerm cData24916 cData4 :=
  (.add cData25044 cData25046)

def cData25048 : TypedTerm cData24916 cData5 :=
  (.pair cData25039 cData25047)

def cData25049 : List Ty :=
  [cData8, cData16, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData25050 : List Ty :=
  [cData5, cData8, cData16, cData8, cData5, cData5, cData105, cData5, cData12, cData2]

def cData25051 : TypedTerm cData25050 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData25052 : TypedTerm cData25050 cData11 :=
  (.snd cData25051)

def cData25053 : TypedTerm cData25050 cData10 :=
  (.snd cData25052)

def cData25054 : TypedTerm cData25050 cData9 :=
  (.snd cData25053)

def cData25055 : TypedTerm cData25050 cData8 :=
  (.bound (.succ .zero))

def cData25056 : TypedTerm cData25050 cData6 :=
  (.app cData25054 cData25055)

def cData25057 : TypedTerm cData25050 cData5 :=
  (.fst cData25053)

def cData25058 : TypedTerm cData25050 cData4 :=
  (.fst cData25057)

def cData25059 : TypedTerm cData25050 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData25060 : TypedTerm cData25050 cData4 :=
  (.fst cData25059)

def cData25061 : TypedTerm cData25050 cData4 :=
  (.star cData25060)

def cData25062 : TypedTerm cData25050 cData4 :=
  (.mul cData25058 cData25061)

def cData25063 : TypedTerm cData25050 cData4 :=
  (.star cData25058)

def cData25064 : TypedTerm cData25050 cData4 :=
  (.mul cData25060 cData25063)

def cData25065 : TypedTerm cData25050 cData4 :=
  (.neg cData25064)

def cData25066 : TypedTerm cData25050 cData4 :=
  (.add cData25062 cData25065)

def cData25067 : TypedTerm cData25050 cData4 :=
  (.snd cData25057)

def cData25068 : TypedTerm cData25050 cData4 :=
  (.snd cData25059)

def cData25069 : TypedTerm cData25050 cData4 :=
  (.star cData25068)

def cData25070 : TypedTerm cData25050 cData4 :=
  (.mul cData25067 cData25069)

def cData25071 : TypedTerm cData25050 cData4 :=
  (.star cData25067)

def cData25072 : TypedTerm cData25050 cData4 :=
  (.mul cData25068 cData25071)

def cData25073 : TypedTerm cData25050 cData4 :=
  (.neg cData25072)

def cData25074 : TypedTerm cData25050 cData4 :=
  (.add cData25070 cData25073)

def cData25075 : TypedTerm cData25050 cData4 :=
  (.add cData25066 cData25074)

def cData25076 : TypedTerm cData25050 cData4 :=
  (.add cData25066 cData25075)

def cData25077 : TypedTerm cData25050 cData4 :=
  (.star cData25076)

def cData25078 : TypedTerm cData25050 cData5 :=
  (.bound .zero)

def cData25079 : TypedTerm cData25050 cData4 :=
  (.fst cData25078)

def cData25080 : TypedTerm cData25050 cData4 :=
  (.mul cData25077 cData25079)

def cData25081 : TypedTerm cData25050 cData4 :=
  (.mul cData25067 cData25061)

def cData25082 : TypedTerm cData25050 cData4 :=
  (.mul cData25068 cData25063)

def cData25083 : TypedTerm cData25050 cData4 :=
  (.neg cData25082)

def cData25084 : TypedTerm cData25050 cData4 :=
  (.add cData25081 cData25083)

def cData25085 : TypedTerm cData25050 cData4 :=
  (.star cData25084)

def cData25086 : TypedTerm cData25050 cData4 :=
  (.snd cData25078)

def cData25087 : TypedTerm cData25050 cData4 :=
  (.mul cData25085 cData25086)

def cData25088 : TypedTerm cData25050 cData4 :=
  (.add cData25080 cData25087)

def cData25089 : TypedTerm cData25050 cData4 :=
  (.mul cData25058 cData25069)

def cData25090 : TypedTerm cData25050 cData4 :=
  (.mul cData25060 cData25071)

def cData25091 : TypedTerm cData25050 cData4 :=
  (.neg cData25090)

def cData25092 : TypedTerm cData25050 cData4 :=
  (.add cData25089 cData25091)

def cData25093 : TypedTerm cData25050 cData4 :=
  (.star cData25092)

def cData25094 : TypedTerm cData25050 cData4 :=
  (.mul cData25093 cData25079)

def cData25095 : TypedTerm cData25050 cData4 :=
  (.add cData25074 cData25075)

def cData25096 : TypedTerm cData25050 cData4 :=
  (.star cData25095)

def cData25097 : TypedTerm cData25050 cData4 :=
  (.mul cData25096 cData25086)

def cData25098 : TypedTerm cData25050 cData4 :=
  (.add cData25094 cData25097)

def cData25099 : TypedTerm cData25050 cData5 :=
  (.pair cData25088 cData25098)

def cData25100 : TypedTerm cData25050 cData4 :=
  (.app cData25056 cData25099)

def cData25101 : TypedTerm cData25049 cData6 :=
  (.lam cData25100)

def cData25102 : TypedTerm cData24916 cData9 :=
  (.lam cData25101)

def cData25103 : TypedTerm cData24916 cData10 :=
  (.pair cData25048 cData25102)

def cData25104 : TypedTerm cData24916 cData11 :=
  (.pair cData25012 cData25103)

def cData25105 : TypedTerm cData24916 cData12 :=
  (.pair cData25011 cData25104)

def cData25106 : TypedTerm cData24916 cData105 :=
  (.pair cData25011 cData25105)

def cData25107 : TypedTerm cData24916 cData12 :=
  (.snd cData25106)

def cData25108 : TypedTerm cData24916 cData11 :=
  (.snd cData25107)

def cData25109 : TypedTerm cData24916 cData10 :=
  (.snd cData25108)

def cData25110 : TypedTerm cData24916 cData9 :=
  (.snd cData25109)

def cData25111 : TypedTerm cData24916 cData6 :=
  (.app cData25110 cData24921)

def cData25112 : TypedTerm cData24925 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData25113 : TypedTerm cData24925 cData11 :=
  (.snd cData25112)

def cData25114 : TypedTerm cData24925 cData10 :=
  (.snd cData25113)

def cData25115 : TypedTerm cData24925 cData5 :=
  (.fst cData25114)

def cData25116 : TypedTerm cData24925 cData4 :=
  (.fst cData25115)

def cData25117 : TypedTerm cData24925 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25118 : TypedTerm cData24925 cData4 :=
  (.fst cData25117)

def cData25119 : TypedTerm cData24925 cData4 :=
  (.star cData25118)

def cData25120 : TypedTerm cData24925 cData4 :=
  (.mul cData25116 cData25119)

def cData25121 : TypedTerm cData24925 cData4 :=
  (.star cData25116)

def cData25122 : TypedTerm cData24925 cData4 :=
  (.mul cData25118 cData25121)

def cData25123 : TypedTerm cData24925 cData4 :=
  (.neg cData25122)

def cData25124 : TypedTerm cData24925 cData4 :=
  (.add cData25120 cData25123)

def cData25125 : TypedTerm cData24925 cData4 :=
  (.snd cData25115)

def cData25126 : TypedTerm cData24925 cData4 :=
  (.snd cData25117)

def cData25127 : TypedTerm cData24925 cData4 :=
  (.star cData25126)

def cData25128 : TypedTerm cData24925 cData4 :=
  (.mul cData25125 cData25127)

def cData25129 : TypedTerm cData24925 cData4 :=
  (.star cData25125)

def cData25130 : TypedTerm cData24925 cData4 :=
  (.mul cData25126 cData25129)

def cData25131 : TypedTerm cData24925 cData4 :=
  (.neg cData25130)

def cData25132 : TypedTerm cData24925 cData4 :=
  (.add cData25128 cData25131)

def cData25133 : TypedTerm cData24925 cData4 :=
  (.add cData25124 cData25132)

def cData25134 : TypedTerm cData24925 cData4 :=
  (.add cData25124 cData25133)

def cData25135 : TypedTerm cData24925 cData4 :=
  (.mul cData25134 cData24933)

def cData25136 : TypedTerm cData24925 cData4 :=
  (.mul cData25116 cData25127)

def cData25137 : TypedTerm cData24925 cData4 :=
  (.mul cData25118 cData25129)

def cData25138 : TypedTerm cData24925 cData4 :=
  (.neg cData25137)

def cData25139 : TypedTerm cData24925 cData4 :=
  (.add cData25136 cData25138)

def cData25140 : TypedTerm cData24925 cData4 :=
  (.mul cData25139 cData24937)

def cData25141 : TypedTerm cData24925 cData4 :=
  (.add cData25135 cData25140)

def cData25142 : TypedTerm cData24925 cData4 :=
  (.mul cData25125 cData25119)

def cData25143 : TypedTerm cData24925 cData4 :=
  (.mul cData25126 cData25121)

def cData25144 : TypedTerm cData24925 cData4 :=
  (.neg cData25143)

def cData25145 : TypedTerm cData24925 cData4 :=
  (.add cData25142 cData25144)

def cData25146 : TypedTerm cData24925 cData4 :=
  (.mul cData25145 cData24933)

def cData25147 : TypedTerm cData24925 cData4 :=
  (.add cData25132 cData25133)

def cData25148 : TypedTerm cData24925 cData4 :=
  (.mul cData25147 cData24937)

def cData25149 : TypedTerm cData24925 cData4 :=
  (.add cData25146 cData25148)

def cData25150 : TypedTerm cData24925 cData5 :=
  (.pair cData25141 cData25149)

def cData25151 : TypedTerm cData24925 cData4 :=
  (.fst cData25150)

def cData25152 : TypedTerm cData24925 cData4 :=
  (.star cData25151)

def cData25153 : TypedTerm cData24925 cData4 :=
  (.mul cData24931 cData25152)

def cData25154 : TypedTerm cData24925 cData4 :=
  (.snd cData25150)

def cData25155 : TypedTerm cData24925 cData4 :=
  (.star cData25154)

def cData25156 : TypedTerm cData24925 cData4 :=
  (.mul cData24936 cData25155)

def cData25157 : TypedTerm cData24925 cData4 :=
  (.add cData25153 cData25156)

def cData25158 : TypedTerm cData24925 cData4 :=
  (.add cData24929 cData25157)

def cData25159 : TypedTerm cData24925 cData4 :=
  (.mul cData25158 cData25158)

def cData25160 : TypedTerm cData24925 cData4 :=
  (.mul cData25159 cData25158)

def cData25161 : TypedTerm cData24925 cData4 :=
  (.neg cData25157)

def cData25162 : TypedTerm cData24925 cData4 :=
  (.add cData24929 cData25161)

def cData25163 : TypedTerm cData24925 cData4 :=
  (.mul cData25162 cData25162)

def cData25164 : TypedTerm cData24925 cData4 :=
  (.mul cData25163 cData25162)

def cData25165 : TypedTerm cData24925 cData4 :=
  (.inv cData25164)

def cData25166 : TypedTerm cData24925 cData4 :=
  (.ite cData24928 cData25160 cData25165)

def cData25167 : TypedTerm cData24925 cData4 :=
  (.mul cData24927 cData25166)

def cData25168 : TypedTerm cData24923 cData4 :=
  (.sum cData24924 cData25167)

def cData25169 : TypedTerm cData24916 cData6 :=
  (.lam cData25168)

def cData25170 : TypedFormula cData24916 :=
  (.eq cData25111 cData25169)

def cData25171 : TypedFormula cData24916 :=
  (.imp cData24953 cData25170)

def cData25172 : TypedFormula cData24779 :=
  (.all cData16 cData25171)

def cData25173 : TypedFormula cData1376 :=
  (.all cData8 cData25172)

def cData25174 : TypedFormula cData1376 :=
  (.conj cData24915 cData25173)

def cData25175 : TypedFormula cData1376 :=
  (.conj cData24886 cData25174)

def cData25176 : TypedFormula cData1376 :=
  (.conj cData24883 cData25175)

def cData25177 : TypedFormula cData1376 :=
  (.conj cData24880 cData25176)

def cData25178 : TypedFormula cData1376 :=
  (.conj cData24692 cData25177)

def cData25179 : TypedFormula cData1375 :=
  (.ex cData5 cData25178)

def cData25180 : TypedFormula cData1375 :=
  (.conj cData24557 cData25179)

def cData25181 : TypedFormula cData1375 :=
  (.conj cData24680 cData25180)

def cData25182 : TypedFormula cData1375 :=
  (.imp cData1442 cData25181)

def cData25183 : TypedFormula cData1375 :=
  (.imp cData24557 cData25182)

def cData25184 : TypedFormula cData1375 :=
  (.imp cData24527 cData25183)

def cData25185 : TypedFormula cData1330 :=
  (.all cData5 cData25184)

def cData25186 : List Ty :=
  [cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25187 : List Ty :=
  [cData16, cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25188 : TypedTerm cData25187 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData25189 : TypedTerm cData25187 cData11 :=
  (.snd cData25188)

def cData25190 : TypedTerm cData25187 cData10 :=
  (.snd cData25189)

def cData25191 : TypedTerm cData25187 cData9 :=
  (.snd cData25190)

def cData25192 : TypedTerm cData25187 cData8 :=
  (.bound (.succ .zero))

def cData25193 : TypedTerm cData25187 cData6 :=
  (.app cData25191 cData25192)

def cData25194 : List Ty :=
  [cData5, cData16, cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25195 : TypedTerm cData25194 cData16 :=
  (.bound (.succ .zero))

def cData25196 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25197 : TypedTerm cData25196 cData15 :=
  (.bound .zero)

def cData25198 : TypedTerm cData25196 cData4 :=
  (.fst cData25197)

def cData25199 : TypedTerm cData25196 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData25200 : TypedTerm cData25196 cData4 :=
  .one

def cData25201 : TypedTerm cData25196 cData5 :=
  (.bound (.succ .zero))

def cData25202 : TypedTerm cData25196 cData4 :=
  (.fst cData25201)

def cData25203 : TypedTerm cData25196 cData5 :=
  (.snd cData25197)

def cData25204 : TypedTerm cData25196 cData4 :=
  (.fst cData25203)

def cData25205 : TypedTerm cData25196 cData4 :=
  (.star cData25204)

def cData25206 : TypedTerm cData25196 cData4 :=
  (.mul cData25202 cData25205)

def cData25207 : TypedTerm cData25196 cData4 :=
  (.snd cData25201)

def cData25208 : TypedTerm cData25196 cData4 :=
  (.snd cData25203)

def cData25209 : TypedTerm cData25196 cData4 :=
  (.star cData25208)

def cData25210 : TypedTerm cData25196 cData4 :=
  (.mul cData25207 cData25209)

def cData25211 : TypedTerm cData25196 cData4 :=
  (.add cData25206 cData25210)

def cData25212 : TypedTerm cData25196 cData4 :=
  (.add cData25200 cData25211)

def cData25213 : TypedTerm cData25196 cData4 :=
  (.mul cData25212 cData25212)

def cData25214 : TypedTerm cData25196 cData4 :=
  (.mul cData25213 cData25212)

def cData25215 : TypedTerm cData25196 cData4 :=
  (.neg cData25211)

def cData25216 : TypedTerm cData25196 cData4 :=
  (.add cData25200 cData25215)

def cData25217 : TypedTerm cData25196 cData4 :=
  (.mul cData25216 cData25216)

def cData25218 : TypedTerm cData25196 cData4 :=
  (.mul cData25217 cData25216)

def cData25219 : TypedTerm cData25196 cData4 :=
  (.inv cData25218)

def cData25220 : TypedTerm cData25196 cData4 :=
  (.ite cData25199 cData25214 cData25219)

def cData25221 : TypedTerm cData25196 cData4 :=
  (.mul cData25198 cData25220)

def cData25222 : TypedTerm cData25194 cData4 :=
  (.sum cData25195 cData25221)

def cData25223 : TypedTerm cData25187 cData6 :=
  (.lam cData25222)

def cData25224 : TypedFormula cData25187 :=
  (.eq cData25193 cData25223)

def cData25225 : TypedFormula cData25186 :=
  (.ex cData16 cData25224)

def cData25226 : TypedFormula cData12394 :=
  (.all cData8 cData25225)

def cData25227 : TypedTerm cData12394 cData12 :=
  (.bound (.succ .zero))

def cData25228 : TypedTerm cData12394 cData7 :=
  (.fst cData25227)

def cData25229 : List Ty :=
  [cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25230 : List Ty :=
  [cData5, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25231 : TypedTerm cData25230 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData25232 : TypedTerm cData25230 cData4 :=
  .one

def cData25233 : TypedTerm cData25230 cData5 :=
  (.bound (.succ .zero))

def cData25234 : TypedTerm cData25230 cData4 :=
  (.fst cData25233)

def cData25235 : TypedTerm cData25230 cData5 :=
  (.bound .zero)

def cData25236 : TypedTerm cData25230 cData4 :=
  (.fst cData25235)

def cData25237 : TypedTerm cData25230 cData4 :=
  (.star cData25236)

def cData25238 : TypedTerm cData25230 cData4 :=
  (.mul cData25234 cData25237)

def cData25239 : TypedTerm cData25230 cData4 :=
  (.snd cData25233)

def cData25240 : TypedTerm cData25230 cData4 :=
  (.snd cData25235)

def cData25241 : TypedTerm cData25230 cData4 :=
  (.star cData25240)

def cData25242 : TypedTerm cData25230 cData4 :=
  (.mul cData25239 cData25241)

def cData25243 : TypedTerm cData25230 cData4 :=
  (.add cData25238 cData25242)

def cData25244 : TypedTerm cData25230 cData4 :=
  (.add cData25232 cData25243)

def cData25245 : TypedTerm cData25230 cData4 :=
  (.mul cData25244 cData25244)

def cData25246 : TypedTerm cData25230 cData4 :=
  (.mul cData25245 cData25244)

def cData25247 : TypedTerm cData25230 cData4 :=
  (.neg cData25243)

def cData25248 : TypedTerm cData25230 cData4 :=
  (.add cData25232 cData25247)

def cData25249 : TypedTerm cData25230 cData4 :=
  (.mul cData25248 cData25248)

def cData25250 : TypedTerm cData25230 cData4 :=
  (.mul cData25249 cData25248)

def cData25251 : TypedTerm cData25230 cData4 :=
  (.inv cData25250)

def cData25252 : TypedTerm cData25230 cData4 :=
  (.ite cData25231 cData25246 cData25251)

def cData25253 : TypedTerm cData25229 cData6 :=
  (.lam cData25252)

def cData25254 : TypedTerm cData12394 cData7 :=
  (.lam cData25253)

def cData25255 : TypedFormula cData12394 :=
  (.eq cData25228 cData25254)

def cData25256 : TypedTerm cData12394 cData11 :=
  (.snd cData25227)

def cData25257 : TypedTerm cData12394 cData4 :=
  (.fst cData25256)

def cData25258 : TypedTerm cData12394 cData4 :=
  (.star cData25257)

def cData25259 : TypedTerm cData12394 cData4 :=
  (.mul cData25258 cData25257)

def cData25260 : TypedTerm cData12394 cData4 :=
  .one

def cData25261 : TypedFormula cData12394 :=
  (.eq cData25259 cData25260)

def cData25262 : TypedTerm cData12394 cData10 :=
  (.snd cData25256)

def cData25263 : TypedTerm cData12394 cData5 :=
  (.fst cData25262)

def cData25264 : TypedTerm cData12394 cData4 :=
  (.fst cData25263)

def cData25265 : TypedTerm cData12394 cData4 :=
  (.star cData25264)

def cData25266 : TypedTerm cData12394 cData4 :=
  (.mul cData25265 cData25264)

def cData25267 : TypedTerm cData12394 cData4 :=
  (.snd cData25263)

def cData25268 : TypedTerm cData12394 cData4 :=
  (.star cData25267)

def cData25269 : TypedTerm cData12394 cData4 :=
  (.mul cData25268 cData25267)

def cData25270 : TypedTerm cData12394 cData4 :=
  (.add cData25266 cData25269)

def cData25271 : TypedFormula cData12394 :=
  (.eq cData25270 cData25260)

def cData25272 : TypedFormula cData12394 :=
  (.conj cData25261 cData25271)

def cData25273 : TypedFormula cData12394 :=
  (.conj cData25255 cData25272)

def cData25274 : TypedTerm cData12394 cData5 :=
  (.bound .zero)

def cData25275 : TypedTerm cData12394 cData4 :=
  (.fst cData25274)

def cData25276 : TypedTerm cData12394 cData4 :=
  (.mul cData25265 cData25275)

def cData25277 : TypedTerm cData12394 cData4 :=
  (.snd cData25274)

def cData25278 : TypedTerm cData12394 cData4 :=
  (.mul cData25268 cData25277)

def cData25279 : TypedTerm cData12394 cData4 :=
  (.add cData25276 cData25278)

def cData25280 : TypedTerm cData12394 cData4 :=
  .zero

def cData25281 : TypedFormula cData12394 :=
  (.eq cData25279 cData25280)

def cData25282 : TypedTerm cData12394 cData4 :=
  (.mul cData25264 cData25277)

def cData25283 : TypedTerm cData12394 cData4 :=
  (.mul cData25267 cData25275)

def cData25284 : TypedTerm cData12394 cData4 :=
  (.neg cData25283)

def cData25285 : TypedTerm cData12394 cData4 :=
  (.add cData25282 cData25284)

def cData25286 : TypedFormula cData12394 :=
  (.eq cData25285 cData25257)

def cData25287 : TypedFormula cData12394 :=
  (.conj cData25281 cData25286)

def cData25288 : List Ty :=
  [cData5, cData5, cData16, cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25289 : TypedTerm cData25288 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData25290 : TypedTerm cData25288 cData7 :=
  (.fst cData25289)

def cData25291 : TypedTerm cData25288 cData11 :=
  (.snd cData25289)

def cData25292 : TypedTerm cData25288 cData10 :=
  (.snd cData25291)

def cData25293 : TypedTerm cData25288 cData5 :=
  (.fst cData25292)

def cData25294 : TypedTerm cData25288 cData4 :=
  (.fst cData25293)

def cData25295 : TypedTerm cData25288 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25296 : TypedTerm cData25288 cData4 :=
  (.fst cData25295)

def cData25297 : TypedTerm cData25288 cData4 :=
  (.star cData25296)

def cData25298 : TypedTerm cData25288 cData4 :=
  (.mul cData25294 cData25297)

def cData25299 : TypedTerm cData25288 cData4 :=
  (.star cData25294)

def cData25300 : TypedTerm cData25288 cData4 :=
  (.mul cData25296 cData25299)

def cData25301 : TypedTerm cData25288 cData4 :=
  (.neg cData25300)

def cData25302 : TypedTerm cData25288 cData4 :=
  (.add cData25298 cData25301)

def cData25303 : TypedTerm cData25288 cData4 :=
  (.snd cData25293)

def cData25304 : TypedTerm cData25288 cData4 :=
  (.snd cData25295)

def cData25305 : TypedTerm cData25288 cData4 :=
  (.star cData25304)

def cData25306 : TypedTerm cData25288 cData4 :=
  (.mul cData25303 cData25305)

def cData25307 : TypedTerm cData25288 cData4 :=
  (.star cData25303)

def cData25308 : TypedTerm cData25288 cData4 :=
  (.mul cData25304 cData25307)

def cData25309 : TypedTerm cData25288 cData4 :=
  (.neg cData25308)

def cData25310 : TypedTerm cData25288 cData4 :=
  (.add cData25306 cData25309)

def cData25311 : TypedTerm cData25288 cData4 :=
  (.add cData25302 cData25310)

def cData25312 : TypedTerm cData25288 cData4 :=
  (.add cData25302 cData25311)

def cData25313 : TypedTerm cData25288 cData5 :=
  (.bound (.succ .zero))

def cData25314 : TypedTerm cData25288 cData4 :=
  (.fst cData25313)

def cData25315 : TypedTerm cData25288 cData4 :=
  (.mul cData25312 cData25314)

def cData25316 : TypedTerm cData25288 cData4 :=
  (.mul cData25294 cData25305)

def cData25317 : TypedTerm cData25288 cData4 :=
  (.mul cData25296 cData25307)

def cData25318 : TypedTerm cData25288 cData4 :=
  (.neg cData25317)

def cData25319 : TypedTerm cData25288 cData4 :=
  (.add cData25316 cData25318)

def cData25320 : TypedTerm cData25288 cData4 :=
  (.snd cData25313)

def cData25321 : TypedTerm cData25288 cData4 :=
  (.mul cData25319 cData25320)

def cData25322 : TypedTerm cData25288 cData4 :=
  (.add cData25315 cData25321)

def cData25323 : TypedTerm cData25288 cData4 :=
  (.mul cData25303 cData25297)

def cData25324 : TypedTerm cData25288 cData4 :=
  (.mul cData25304 cData25299)

def cData25325 : TypedTerm cData25288 cData4 :=
  (.neg cData25324)

def cData25326 : TypedTerm cData25288 cData4 :=
  (.add cData25323 cData25325)

def cData25327 : TypedTerm cData25288 cData4 :=
  (.mul cData25326 cData25314)

def cData25328 : TypedTerm cData25288 cData4 :=
  (.add cData25310 cData25311)

def cData25329 : TypedTerm cData25288 cData4 :=
  (.mul cData25328 cData25320)

def cData25330 : TypedTerm cData25288 cData4 :=
  (.add cData25327 cData25329)

def cData25331 : TypedTerm cData25288 cData5 :=
  (.pair cData25322 cData25330)

def cData25332 : TypedTerm cData25288 cData6 :=
  (.app cData25290 cData25331)

def cData25333 : TypedTerm cData25288 cData5 :=
  (.bound .zero)

def cData25334 : TypedTerm cData25288 cData4 :=
  (.fst cData25333)

def cData25335 : TypedTerm cData25288 cData4 :=
  (.mul cData25312 cData25334)

def cData25336 : TypedTerm cData25288 cData4 :=
  (.snd cData25333)

def cData25337 : TypedTerm cData25288 cData4 :=
  (.mul cData25319 cData25336)

def cData25338 : TypedTerm cData25288 cData4 :=
  (.add cData25335 cData25337)

def cData25339 : TypedTerm cData25288 cData4 :=
  (.mul cData25326 cData25334)

def cData25340 : TypedTerm cData25288 cData4 :=
  (.mul cData25328 cData25336)

def cData25341 : TypedTerm cData25288 cData4 :=
  (.add cData25339 cData25340)

def cData25342 : TypedTerm cData25288 cData5 :=
  (.pair cData25338 cData25341)

def cData25343 : TypedTerm cData25288 cData4 :=
  (.app cData25332 cData25342)

def cData25344 : TypedTerm cData25194 cData6 :=
  (.lam cData25343)

def cData25345 : TypedTerm cData25187 cData7 :=
  (.lam cData25344)

def cData25346 : TypedTerm cData25187 cData4 :=
  (.fst cData25189)

def cData25347 : TypedTerm cData25187 cData5 :=
  (.fst cData25190)

def cData25348 : TypedTerm cData25187 cData4 :=
  (.fst cData25347)

def cData25349 : TypedTerm cData25187 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData25350 : TypedTerm cData25187 cData4 :=
  (.fst cData25349)

def cData25351 : TypedTerm cData25187 cData4 :=
  (.star cData25350)

def cData25352 : TypedTerm cData25187 cData4 :=
  (.mul cData25348 cData25351)

def cData25353 : TypedTerm cData25187 cData4 :=
  (.star cData25348)

def cData25354 : TypedTerm cData25187 cData4 :=
  (.mul cData25350 cData25353)

def cData25355 : TypedTerm cData25187 cData4 :=
  (.neg cData25354)

def cData25356 : TypedTerm cData25187 cData4 :=
  (.add cData25352 cData25355)

def cData25357 : TypedTerm cData25187 cData4 :=
  (.snd cData25347)

def cData25358 : TypedTerm cData25187 cData4 :=
  (.snd cData25349)

def cData25359 : TypedTerm cData25187 cData4 :=
  (.star cData25358)

def cData25360 : TypedTerm cData25187 cData4 :=
  (.mul cData25357 cData25359)

def cData25361 : TypedTerm cData25187 cData4 :=
  (.star cData25357)

def cData25362 : TypedTerm cData25187 cData4 :=
  (.mul cData25358 cData25361)

def cData25363 : TypedTerm cData25187 cData4 :=
  (.neg cData25362)

def cData25364 : TypedTerm cData25187 cData4 :=
  (.add cData25360 cData25363)

def cData25365 : TypedTerm cData25187 cData4 :=
  (.add cData25356 cData25364)

def cData25366 : TypedTerm cData25187 cData4 :=
  (.add cData25356 cData25365)

def cData25367 : TypedTerm cData25187 cData4 :=
  (.mul cData25366 cData25348)

def cData25368 : TypedTerm cData25187 cData4 :=
  (.mul cData25348 cData25359)

def cData25369 : TypedTerm cData25187 cData4 :=
  (.mul cData25350 cData25361)

def cData25370 : TypedTerm cData25187 cData4 :=
  (.neg cData25369)

def cData25371 : TypedTerm cData25187 cData4 :=
  (.add cData25368 cData25370)

def cData25372 : TypedTerm cData25187 cData4 :=
  (.mul cData25371 cData25357)

def cData25373 : TypedTerm cData25187 cData4 :=
  (.add cData25367 cData25372)

def cData25374 : TypedTerm cData25187 cData4 :=
  (.mul cData25357 cData25351)

def cData25375 : TypedTerm cData25187 cData4 :=
  (.mul cData25358 cData25353)

def cData25376 : TypedTerm cData25187 cData4 :=
  (.neg cData25375)

def cData25377 : TypedTerm cData25187 cData4 :=
  (.add cData25374 cData25376)

def cData25378 : TypedTerm cData25187 cData4 :=
  (.mul cData25377 cData25348)

def cData25379 : TypedTerm cData25187 cData4 :=
  (.add cData25364 cData25365)

def cData25380 : TypedTerm cData25187 cData4 :=
  (.mul cData25379 cData25357)

def cData25381 : TypedTerm cData25187 cData4 :=
  (.add cData25378 cData25380)

def cData25382 : TypedTerm cData25187 cData5 :=
  (.pair cData25373 cData25381)

def cData25383 : List Ty :=
  [cData8, cData16, cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25384 : List Ty :=
  [cData5, cData8, cData16, cData8, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25385 : TypedTerm cData25384 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData25386 : TypedTerm cData25384 cData11 :=
  (.snd cData25385)

def cData25387 : TypedTerm cData25384 cData10 :=
  (.snd cData25386)

def cData25388 : TypedTerm cData25384 cData9 :=
  (.snd cData25387)

def cData25389 : TypedTerm cData25384 cData8 :=
  (.bound (.succ .zero))

def cData25390 : TypedTerm cData25384 cData6 :=
  (.app cData25388 cData25389)

def cData25391 : TypedTerm cData25384 cData5 :=
  (.fst cData25387)

def cData25392 : TypedTerm cData25384 cData4 :=
  (.fst cData25391)

def cData25393 : TypedTerm cData25384 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25394 : TypedTerm cData25384 cData4 :=
  (.fst cData25393)

def cData25395 : TypedTerm cData25384 cData4 :=
  (.star cData25394)

def cData25396 : TypedTerm cData25384 cData4 :=
  (.mul cData25392 cData25395)

def cData25397 : TypedTerm cData25384 cData4 :=
  (.star cData25392)

def cData25398 : TypedTerm cData25384 cData4 :=
  (.mul cData25394 cData25397)

def cData25399 : TypedTerm cData25384 cData4 :=
  (.neg cData25398)

def cData25400 : TypedTerm cData25384 cData4 :=
  (.add cData25396 cData25399)

def cData25401 : TypedTerm cData25384 cData4 :=
  (.snd cData25391)

def cData25402 : TypedTerm cData25384 cData4 :=
  (.snd cData25393)

def cData25403 : TypedTerm cData25384 cData4 :=
  (.star cData25402)

def cData25404 : TypedTerm cData25384 cData4 :=
  (.mul cData25401 cData25403)

def cData25405 : TypedTerm cData25384 cData4 :=
  (.star cData25401)

def cData25406 : TypedTerm cData25384 cData4 :=
  (.mul cData25402 cData25405)

def cData25407 : TypedTerm cData25384 cData4 :=
  (.neg cData25406)

def cData25408 : TypedTerm cData25384 cData4 :=
  (.add cData25404 cData25407)

def cData25409 : TypedTerm cData25384 cData4 :=
  (.add cData25400 cData25408)

def cData25410 : TypedTerm cData25384 cData4 :=
  (.add cData25400 cData25409)

def cData25411 : TypedTerm cData25384 cData4 :=
  (.star cData25410)

def cData25412 : TypedTerm cData25384 cData5 :=
  (.bound .zero)

def cData25413 : TypedTerm cData25384 cData4 :=
  (.fst cData25412)

def cData25414 : TypedTerm cData25384 cData4 :=
  (.mul cData25411 cData25413)

def cData25415 : TypedTerm cData25384 cData4 :=
  (.mul cData25401 cData25395)

def cData25416 : TypedTerm cData25384 cData4 :=
  (.mul cData25402 cData25397)

def cData25417 : TypedTerm cData25384 cData4 :=
  (.neg cData25416)

def cData25418 : TypedTerm cData25384 cData4 :=
  (.add cData25415 cData25417)

def cData25419 : TypedTerm cData25384 cData4 :=
  (.star cData25418)

def cData25420 : TypedTerm cData25384 cData4 :=
  (.snd cData25412)

def cData25421 : TypedTerm cData25384 cData4 :=
  (.mul cData25419 cData25420)

def cData25422 : TypedTerm cData25384 cData4 :=
  (.add cData25414 cData25421)

def cData25423 : TypedTerm cData25384 cData4 :=
  (.mul cData25392 cData25403)

def cData25424 : TypedTerm cData25384 cData4 :=
  (.mul cData25394 cData25405)

def cData25425 : TypedTerm cData25384 cData4 :=
  (.neg cData25424)

def cData25426 : TypedTerm cData25384 cData4 :=
  (.add cData25423 cData25425)

def cData25427 : TypedTerm cData25384 cData4 :=
  (.star cData25426)

def cData25428 : TypedTerm cData25384 cData4 :=
  (.mul cData25427 cData25413)

def cData25429 : TypedTerm cData25384 cData4 :=
  (.add cData25408 cData25409)

def cData25430 : TypedTerm cData25384 cData4 :=
  (.star cData25429)

def cData25431 : TypedTerm cData25384 cData4 :=
  (.mul cData25430 cData25420)

def cData25432 : TypedTerm cData25384 cData4 :=
  (.add cData25428 cData25431)

def cData25433 : TypedTerm cData25384 cData5 :=
  (.pair cData25422 cData25432)

def cData25434 : TypedTerm cData25384 cData4 :=
  (.app cData25390 cData25433)

def cData25435 : TypedTerm cData25383 cData6 :=
  (.lam cData25434)

def cData25436 : TypedTerm cData25187 cData9 :=
  (.lam cData25435)

def cData25437 : TypedTerm cData25187 cData10 :=
  (.pair cData25382 cData25436)

def cData25438 : TypedTerm cData25187 cData11 :=
  (.pair cData25346 cData25437)

def cData25439 : TypedTerm cData25187 cData12 :=
  (.pair cData25345 cData25438)

def cData25440 : TypedTerm cData25187 cData105 :=
  (.pair cData25345 cData25439)

def cData25441 : TypedTerm cData25187 cData12 :=
  (.snd cData25440)

def cData25442 : TypedTerm cData25187 cData11 :=
  (.snd cData25441)

def cData25443 : TypedTerm cData25187 cData10 :=
  (.snd cData25442)

def cData25444 : TypedTerm cData25187 cData9 :=
  (.snd cData25443)

def cData25445 : TypedTerm cData25187 cData6 :=
  (.app cData25444 cData25192)

def cData25446 : TypedFormula cData25187 :=
  (.eq cData25445 cData25223)

def cData25447 : TypedFormula cData25186 :=
  (.ex cData16 cData25446)

def cData25448 : TypedFormula cData12394 :=
  (.all cData8 cData25447)

def cData25449 : TypedTerm cData25229 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData25450 : TypedTerm cData25229 cData11 :=
  (.snd cData25449)

def cData25451 : TypedTerm cData25229 cData10 :=
  (.snd cData25450)

def cData25452 : TypedTerm cData25229 cData5 :=
  (.fst cData25451)

def cData25453 : TypedTerm cData25229 cData4 :=
  (.fst cData25452)

def cData25454 : TypedTerm cData25229 cData4 :=
  (.star cData25453)

def cData25455 : TypedTerm cData25229 cData5 :=
  (.bound .zero)

def cData25456 : TypedTerm cData25229 cData4 :=
  (.fst cData25455)

def cData25457 : TypedTerm cData25229 cData4 :=
  (.mul cData25454 cData25456)

def cData25458 : TypedTerm cData25229 cData4 :=
  (.snd cData25452)

def cData25459 : TypedTerm cData25229 cData4 :=
  (.star cData25458)

def cData25460 : TypedTerm cData25229 cData4 :=
  (.snd cData25455)

def cData25461 : TypedTerm cData25229 cData4 :=
  (.mul cData25459 cData25460)

def cData25462 : TypedTerm cData25229 cData4 :=
  (.add cData25457 cData25461)

def cData25463 : TypedTerm cData25229 cData4 :=
  .zero

def cData25464 : TypedFormula cData25229 :=
  (.eq cData25462 cData25463)

def cData25465 : TypedTerm cData25229 cData4 :=
  (.mul cData25453 cData25460)

def cData25466 : TypedTerm cData25229 cData4 :=
  (.mul cData25458 cData25456)

def cData25467 : TypedTerm cData25229 cData4 :=
  (.neg cData25466)

def cData25468 : TypedTerm cData25229 cData4 :=
  (.add cData25465 cData25467)

def cData25469 : TypedTerm cData25229 cData4 :=
  (.fst cData25450)

def cData25470 : TypedFormula cData25229 :=
  (.eq cData25468 cData25469)

def cData25471 : TypedFormula cData25229 :=
  (.conj cData25464 cData25470)

def cData25472 : List Ty :=
  [cData5, cData5, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25473 : TypedTerm cData25472 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25474 : TypedTerm cData25472 cData7 :=
  (.fst cData25473)

def cData25475 : TypedTerm cData25472 cData11 :=
  (.snd cData25473)

def cData25476 : TypedTerm cData25472 cData10 :=
  (.snd cData25475)

def cData25477 : TypedTerm cData25472 cData5 :=
  (.fst cData25476)

def cData25478 : TypedTerm cData25472 cData4 :=
  (.fst cData25477)

def cData25479 : TypedTerm cData25472 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData25480 : TypedTerm cData25472 cData4 :=
  (.fst cData25479)

def cData25481 : TypedTerm cData25472 cData4 :=
  (.star cData25480)

def cData25482 : TypedTerm cData25472 cData4 :=
  (.mul cData25478 cData25481)

def cData25483 : TypedTerm cData25472 cData4 :=
  (.star cData25478)

def cData25484 : TypedTerm cData25472 cData4 :=
  (.mul cData25480 cData25483)

def cData25485 : TypedTerm cData25472 cData4 :=
  (.neg cData25484)

def cData25486 : TypedTerm cData25472 cData4 :=
  (.add cData25482 cData25485)

def cData25487 : TypedTerm cData25472 cData4 :=
  (.snd cData25477)

def cData25488 : TypedTerm cData25472 cData4 :=
  (.snd cData25479)

def cData25489 : TypedTerm cData25472 cData4 :=
  (.star cData25488)

def cData25490 : TypedTerm cData25472 cData4 :=
  (.mul cData25487 cData25489)

def cData25491 : TypedTerm cData25472 cData4 :=
  (.star cData25487)

def cData25492 : TypedTerm cData25472 cData4 :=
  (.mul cData25488 cData25491)

def cData25493 : TypedTerm cData25472 cData4 :=
  (.neg cData25492)

def cData25494 : TypedTerm cData25472 cData4 :=
  (.add cData25490 cData25493)

def cData25495 : TypedTerm cData25472 cData4 :=
  (.add cData25486 cData25494)

def cData25496 : TypedTerm cData25472 cData4 :=
  (.add cData25486 cData25495)

def cData25497 : TypedTerm cData25472 cData5 :=
  (.bound (.succ .zero))

def cData25498 : TypedTerm cData25472 cData4 :=
  (.fst cData25497)

def cData25499 : TypedTerm cData25472 cData4 :=
  (.mul cData25496 cData25498)

def cData25500 : TypedTerm cData25472 cData4 :=
  (.mul cData25478 cData25489)

def cData25501 : TypedTerm cData25472 cData4 :=
  (.mul cData25480 cData25491)

def cData25502 : TypedTerm cData25472 cData4 :=
  (.neg cData25501)

def cData25503 : TypedTerm cData25472 cData4 :=
  (.add cData25500 cData25502)

def cData25504 : TypedTerm cData25472 cData4 :=
  (.snd cData25497)

def cData25505 : TypedTerm cData25472 cData4 :=
  (.mul cData25503 cData25504)

def cData25506 : TypedTerm cData25472 cData4 :=
  (.add cData25499 cData25505)

def cData25507 : TypedTerm cData25472 cData4 :=
  (.mul cData25487 cData25481)

def cData25508 : TypedTerm cData25472 cData4 :=
  (.mul cData25488 cData25483)

def cData25509 : TypedTerm cData25472 cData4 :=
  (.neg cData25508)

def cData25510 : TypedTerm cData25472 cData4 :=
  (.add cData25507 cData25509)

def cData25511 : TypedTerm cData25472 cData4 :=
  (.mul cData25510 cData25498)

def cData25512 : TypedTerm cData25472 cData4 :=
  (.add cData25494 cData25495)

def cData25513 : TypedTerm cData25472 cData4 :=
  (.mul cData25512 cData25504)

def cData25514 : TypedTerm cData25472 cData4 :=
  (.add cData25511 cData25513)

def cData25515 : TypedTerm cData25472 cData5 :=
  (.pair cData25506 cData25514)

def cData25516 : TypedTerm cData25472 cData6 :=
  (.app cData25474 cData25515)

def cData25517 : TypedTerm cData25472 cData5 :=
  (.bound .zero)

def cData25518 : TypedTerm cData25472 cData4 :=
  (.fst cData25517)

def cData25519 : TypedTerm cData25472 cData4 :=
  (.mul cData25496 cData25518)

def cData25520 : TypedTerm cData25472 cData4 :=
  (.snd cData25517)

def cData25521 : TypedTerm cData25472 cData4 :=
  (.mul cData25503 cData25520)

def cData25522 : TypedTerm cData25472 cData4 :=
  (.add cData25519 cData25521)

def cData25523 : TypedTerm cData25472 cData4 :=
  (.mul cData25510 cData25518)

def cData25524 : TypedTerm cData25472 cData4 :=
  (.mul cData25512 cData25520)

def cData25525 : TypedTerm cData25472 cData4 :=
  (.add cData25523 cData25524)

def cData25526 : TypedTerm cData25472 cData5 :=
  (.pair cData25522 cData25525)

def cData25527 : TypedTerm cData25472 cData4 :=
  (.app cData25516 cData25526)

def cData25528 : TypedTerm cData25230 cData6 :=
  (.lam cData25527)

def cData25529 : TypedTerm cData25229 cData7 :=
  (.lam cData25528)

def cData25530 : TypedTerm cData25229 cData5 :=
  (.bound (.succ .zero))

def cData25531 : TypedTerm cData25229 cData4 :=
  (.fst cData25530)

def cData25532 : TypedTerm cData25229 cData4 :=
  (.star cData25531)

def cData25533 : TypedTerm cData25229 cData4 :=
  (.mul cData25453 cData25532)

def cData25534 : TypedTerm cData25229 cData4 :=
  (.mul cData25531 cData25454)

def cData25535 : TypedTerm cData25229 cData4 :=
  (.neg cData25534)

def cData25536 : TypedTerm cData25229 cData4 :=
  (.add cData25533 cData25535)

def cData25537 : TypedTerm cData25229 cData4 :=
  (.snd cData25530)

def cData25538 : TypedTerm cData25229 cData4 :=
  (.star cData25537)

def cData25539 : TypedTerm cData25229 cData4 :=
  (.mul cData25458 cData25538)

def cData25540 : TypedTerm cData25229 cData4 :=
  (.mul cData25537 cData25459)

def cData25541 : TypedTerm cData25229 cData4 :=
  (.neg cData25540)

def cData25542 : TypedTerm cData25229 cData4 :=
  (.add cData25539 cData25541)

def cData25543 : TypedTerm cData25229 cData4 :=
  (.add cData25536 cData25542)

def cData25544 : TypedTerm cData25229 cData4 :=
  (.add cData25536 cData25543)

def cData25545 : TypedTerm cData25229 cData4 :=
  (.mul cData25544 cData25453)

def cData25546 : TypedTerm cData25229 cData4 :=
  (.mul cData25453 cData25538)

def cData25547 : TypedTerm cData25229 cData4 :=
  (.mul cData25531 cData25459)

def cData25548 : TypedTerm cData25229 cData4 :=
  (.neg cData25547)

def cData25549 : TypedTerm cData25229 cData4 :=
  (.add cData25546 cData25548)

def cData25550 : TypedTerm cData25229 cData4 :=
  (.mul cData25549 cData25458)

def cData25551 : TypedTerm cData25229 cData4 :=
  (.add cData25545 cData25550)

def cData25552 : TypedTerm cData25229 cData4 :=
  (.mul cData25458 cData25532)

def cData25553 : TypedTerm cData25229 cData4 :=
  (.mul cData25537 cData25454)

def cData25554 : TypedTerm cData25229 cData4 :=
  (.neg cData25553)

def cData25555 : TypedTerm cData25229 cData4 :=
  (.add cData25552 cData25554)

def cData25556 : TypedTerm cData25229 cData4 :=
  (.mul cData25555 cData25453)

def cData25557 : TypedTerm cData25229 cData4 :=
  (.add cData25542 cData25543)

def cData25558 : TypedTerm cData25229 cData4 :=
  (.mul cData25557 cData25458)

def cData25559 : TypedTerm cData25229 cData4 :=
  (.add cData25556 cData25558)

def cData25560 : TypedTerm cData25229 cData5 :=
  (.pair cData25551 cData25559)

def cData25561 : List Ty :=
  [cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25562 : List Ty :=
  [cData5, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25563 : TypedTerm cData25562 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25564 : TypedTerm cData25562 cData11 :=
  (.snd cData25563)

def cData25565 : TypedTerm cData25562 cData10 :=
  (.snd cData25564)

def cData25566 : TypedTerm cData25562 cData9 :=
  (.snd cData25565)

def cData25567 : TypedTerm cData25562 cData8 :=
  (.bound (.succ .zero))

def cData25568 : TypedTerm cData25562 cData6 :=
  (.app cData25566 cData25567)

def cData25569 : TypedTerm cData25562 cData5 :=
  (.fst cData25565)

def cData25570 : TypedTerm cData25562 cData4 :=
  (.fst cData25569)

def cData25571 : TypedTerm cData25562 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData25572 : TypedTerm cData25562 cData4 :=
  (.fst cData25571)

def cData25573 : TypedTerm cData25562 cData4 :=
  (.star cData25572)

def cData25574 : TypedTerm cData25562 cData4 :=
  (.mul cData25570 cData25573)

def cData25575 : TypedTerm cData25562 cData4 :=
  (.star cData25570)

def cData25576 : TypedTerm cData25562 cData4 :=
  (.mul cData25572 cData25575)

def cData25577 : TypedTerm cData25562 cData4 :=
  (.neg cData25576)

def cData25578 : TypedTerm cData25562 cData4 :=
  (.add cData25574 cData25577)

def cData25579 : TypedTerm cData25562 cData4 :=
  (.snd cData25569)

def cData25580 : TypedTerm cData25562 cData4 :=
  (.snd cData25571)

def cData25581 : TypedTerm cData25562 cData4 :=
  (.star cData25580)

def cData25582 : TypedTerm cData25562 cData4 :=
  (.mul cData25579 cData25581)

def cData25583 : TypedTerm cData25562 cData4 :=
  (.star cData25579)

def cData25584 : TypedTerm cData25562 cData4 :=
  (.mul cData25580 cData25583)

def cData25585 : TypedTerm cData25562 cData4 :=
  (.neg cData25584)

def cData25586 : TypedTerm cData25562 cData4 :=
  (.add cData25582 cData25585)

def cData25587 : TypedTerm cData25562 cData4 :=
  (.add cData25578 cData25586)

def cData25588 : TypedTerm cData25562 cData4 :=
  (.add cData25578 cData25587)

def cData25589 : TypedTerm cData25562 cData4 :=
  (.star cData25588)

def cData25590 : TypedTerm cData25562 cData5 :=
  (.bound .zero)

def cData25591 : TypedTerm cData25562 cData4 :=
  (.fst cData25590)

def cData25592 : TypedTerm cData25562 cData4 :=
  (.mul cData25589 cData25591)

def cData25593 : TypedTerm cData25562 cData4 :=
  (.mul cData25579 cData25573)

def cData25594 : TypedTerm cData25562 cData4 :=
  (.mul cData25580 cData25575)

def cData25595 : TypedTerm cData25562 cData4 :=
  (.neg cData25594)

def cData25596 : TypedTerm cData25562 cData4 :=
  (.add cData25593 cData25595)

def cData25597 : TypedTerm cData25562 cData4 :=
  (.star cData25596)

def cData25598 : TypedTerm cData25562 cData4 :=
  (.snd cData25590)

def cData25599 : TypedTerm cData25562 cData4 :=
  (.mul cData25597 cData25598)

def cData25600 : TypedTerm cData25562 cData4 :=
  (.add cData25592 cData25599)

def cData25601 : TypedTerm cData25562 cData4 :=
  (.mul cData25570 cData25581)

def cData25602 : TypedTerm cData25562 cData4 :=
  (.mul cData25572 cData25583)

def cData25603 : TypedTerm cData25562 cData4 :=
  (.neg cData25602)

def cData25604 : TypedTerm cData25562 cData4 :=
  (.add cData25601 cData25603)

def cData25605 : TypedTerm cData25562 cData4 :=
  (.star cData25604)

def cData25606 : TypedTerm cData25562 cData4 :=
  (.mul cData25605 cData25591)

def cData25607 : TypedTerm cData25562 cData4 :=
  (.add cData25586 cData25587)

def cData25608 : TypedTerm cData25562 cData4 :=
  (.star cData25607)

def cData25609 : TypedTerm cData25562 cData4 :=
  (.mul cData25608 cData25598)

def cData25610 : TypedTerm cData25562 cData4 :=
  (.add cData25606 cData25609)

def cData25611 : TypedTerm cData25562 cData5 :=
  (.pair cData25600 cData25610)

def cData25612 : TypedTerm cData25562 cData4 :=
  (.app cData25568 cData25611)

def cData25613 : TypedTerm cData25561 cData6 :=
  (.lam cData25612)

def cData25614 : TypedTerm cData25229 cData9 :=
  (.lam cData25613)

def cData25615 : TypedTerm cData25229 cData10 :=
  (.pair cData25560 cData25614)

def cData25616 : TypedTerm cData25229 cData11 :=
  (.pair cData25469 cData25615)

def cData25617 : TypedTerm cData25229 cData12 :=
  (.pair cData25529 cData25616)

def cData25618 : TypedTerm cData25229 cData105 :=
  (.pair cData25529 cData25617)

def cData25619 : TypedTerm cData25229 cData7 :=
  (.fst cData25618)

def cData25620 : TypedTerm cData25472 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData25621 : TypedTerm cData25472 cData4 :=
  (.fst cData25620)

def cData25622 : TypedTerm cData25472 cData4 :=
  (.star cData25621)

def cData25623 : TypedTerm cData25472 cData4 :=
  (.mul cData25478 cData25622)

def cData25624 : TypedTerm cData25472 cData4 :=
  (.mul cData25621 cData25483)

def cData25625 : TypedTerm cData25472 cData4 :=
  (.neg cData25624)

def cData25626 : TypedTerm cData25472 cData4 :=
  (.add cData25623 cData25625)

def cData25627 : TypedTerm cData25472 cData4 :=
  (.snd cData25620)

def cData25628 : TypedTerm cData25472 cData4 :=
  (.star cData25627)

def cData25629 : TypedTerm cData25472 cData4 :=
  (.mul cData25487 cData25628)

def cData25630 : TypedTerm cData25472 cData4 :=
  (.mul cData25627 cData25491)

def cData25631 : TypedTerm cData25472 cData4 :=
  (.neg cData25630)

def cData25632 : TypedTerm cData25472 cData4 :=
  (.add cData25629 cData25631)

def cData25633 : TypedTerm cData25472 cData4 :=
  (.add cData25626 cData25632)

def cData25634 : TypedTerm cData25472 cData4 :=
  (.add cData25626 cData25633)

def cData25635 : TypedTerm cData25472 cData4 :=
  (.mul cData25634 cData25498)

def cData25636 : TypedTerm cData25472 cData4 :=
  (.mul cData25478 cData25628)

def cData25637 : TypedTerm cData25472 cData4 :=
  (.mul cData25621 cData25491)

def cData25638 : TypedTerm cData25472 cData4 :=
  (.neg cData25637)

def cData25639 : TypedTerm cData25472 cData4 :=
  (.add cData25636 cData25638)

def cData25640 : TypedTerm cData25472 cData4 :=
  (.mul cData25639 cData25504)

def cData25641 : TypedTerm cData25472 cData4 :=
  (.add cData25635 cData25640)

def cData25642 : TypedTerm cData25472 cData4 :=
  (.mul cData25487 cData25622)

def cData25643 : TypedTerm cData25472 cData4 :=
  (.mul cData25627 cData25483)

def cData25644 : TypedTerm cData25472 cData4 :=
  (.neg cData25643)

def cData25645 : TypedTerm cData25472 cData4 :=
  (.add cData25642 cData25644)

def cData25646 : TypedTerm cData25472 cData4 :=
  (.mul cData25645 cData25498)

def cData25647 : TypedTerm cData25472 cData4 :=
  (.add cData25632 cData25633)

def cData25648 : TypedTerm cData25472 cData4 :=
  (.mul cData25647 cData25504)

def cData25649 : TypedTerm cData25472 cData4 :=
  (.add cData25646 cData25648)

def cData25650 : TypedTerm cData25472 cData5 :=
  (.pair cData25641 cData25649)

def cData25651 : TypedTerm cData25472 cData6 :=
  (.app cData25474 cData25650)

def cData25652 : TypedTerm cData25472 cData4 :=
  (.mul cData25634 cData25518)

def cData25653 : TypedTerm cData25472 cData4 :=
  (.mul cData25639 cData25520)

def cData25654 : TypedTerm cData25472 cData4 :=
  (.add cData25652 cData25653)

def cData25655 : TypedTerm cData25472 cData4 :=
  (.mul cData25645 cData25518)

def cData25656 : TypedTerm cData25472 cData4 :=
  (.mul cData25647 cData25520)

def cData25657 : TypedTerm cData25472 cData4 :=
  (.add cData25655 cData25656)

def cData25658 : TypedTerm cData25472 cData5 :=
  (.pair cData25654 cData25657)

def cData25659 : TypedTerm cData25472 cData4 :=
  (.app cData25651 cData25658)

def cData25660 : TypedTerm cData25230 cData6 :=
  (.lam cData25659)

def cData25661 : TypedTerm cData25229 cData7 :=
  (.lam cData25660)

def cData25662 : TypedFormula cData25229 :=
  (.eq cData25619 cData25661)

def cData25663 : TypedTerm cData25229 cData12 :=
  (.snd cData25618)

def cData25664 : TypedTerm cData25229 cData7 :=
  (.fst cData25663)

def cData25665 : TypedFormula cData25229 :=
  (.eq cData25664 cData25619)

def cData25666 : TypedTerm cData25229 cData11 :=
  (.snd cData25663)

def cData25667 : TypedTerm cData25229 cData4 :=
  (.fst cData25666)

def cData25668 : TypedFormula cData25229 :=
  (.eq cData25667 cData25469)

def cData25669 : TypedTerm cData25229 cData10 :=
  (.snd cData25666)

def cData25670 : TypedTerm cData25229 cData5 :=
  (.fst cData25669)

def cData25671 : TypedTerm cData25229 cData4 :=
  (.star cData25456)

def cData25672 : TypedTerm cData25229 cData4 :=
  (.mul cData25453 cData25671)

def cData25673 : TypedTerm cData25229 cData4 :=
  (.mul cData25456 cData25454)

def cData25674 : TypedTerm cData25229 cData4 :=
  (.neg cData25673)

def cData25675 : TypedTerm cData25229 cData4 :=
  (.add cData25672 cData25674)

def cData25676 : TypedTerm cData25229 cData4 :=
  (.star cData25460)

def cData25677 : TypedTerm cData25229 cData4 :=
  (.mul cData25458 cData25676)

def cData25678 : TypedTerm cData25229 cData4 :=
  (.mul cData25460 cData25459)

def cData25679 : TypedTerm cData25229 cData4 :=
  (.neg cData25678)

def cData25680 : TypedTerm cData25229 cData4 :=
  (.add cData25677 cData25679)

def cData25681 : TypedTerm cData25229 cData4 :=
  (.add cData25675 cData25680)

def cData25682 : TypedTerm cData25229 cData4 :=
  (.add cData25675 cData25681)

def cData25683 : TypedTerm cData25229 cData4 :=
  (.mul cData25682 cData25453)

def cData25684 : TypedTerm cData25229 cData4 :=
  (.mul cData25453 cData25676)

def cData25685 : TypedTerm cData25229 cData4 :=
  (.mul cData25456 cData25459)

def cData25686 : TypedTerm cData25229 cData4 :=
  (.neg cData25685)

def cData25687 : TypedTerm cData25229 cData4 :=
  (.add cData25684 cData25686)

def cData25688 : TypedTerm cData25229 cData4 :=
  (.mul cData25687 cData25458)

def cData25689 : TypedTerm cData25229 cData4 :=
  (.add cData25683 cData25688)

def cData25690 : TypedTerm cData25229 cData4 :=
  (.mul cData25458 cData25671)

def cData25691 : TypedTerm cData25229 cData4 :=
  (.mul cData25460 cData25454)

def cData25692 : TypedTerm cData25229 cData4 :=
  (.neg cData25691)

def cData25693 : TypedTerm cData25229 cData4 :=
  (.add cData25690 cData25692)

def cData25694 : TypedTerm cData25229 cData4 :=
  (.mul cData25693 cData25453)

def cData25695 : TypedTerm cData25229 cData4 :=
  (.add cData25680 cData25681)

def cData25696 : TypedTerm cData25229 cData4 :=
  (.mul cData25695 cData25458)

def cData25697 : TypedTerm cData25229 cData4 :=
  (.add cData25694 cData25696)

def cData25698 : TypedTerm cData25229 cData5 :=
  (.pair cData25689 cData25697)

def cData25699 : TypedFormula cData25229 :=
  (.eq cData25670 cData25698)

def cData25700 : List Ty :=
  [cData16, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25701 : TypedTerm cData25700 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25702 : TypedTerm cData25700 cData11 :=
  (.snd cData25701)

def cData25703 : TypedTerm cData25700 cData10 :=
  (.snd cData25702)

def cData25704 : TypedTerm cData25700 cData9 :=
  (.snd cData25703)

def cData25705 : TypedTerm cData25700 cData8 :=
  (.bound (.succ .zero))

def cData25706 : TypedTerm cData25700 cData6 :=
  (.app cData25704 cData25705)

def cData25707 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25708 : TypedTerm cData25707 cData16 :=
  (.bound (.succ .zero))

def cData25709 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25710 : TypedTerm cData25709 cData15 :=
  (.bound .zero)

def cData25711 : TypedTerm cData25709 cData4 :=
  (.fst cData25710)

def cData25712 : TypedTerm cData25709 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData25713 : TypedTerm cData25709 cData4 :=
  .one

def cData25714 : TypedTerm cData25709 cData5 :=
  (.bound (.succ .zero))

def cData25715 : TypedTerm cData25709 cData4 :=
  (.fst cData25714)

def cData25716 : TypedTerm cData25709 cData5 :=
  (.snd cData25710)

def cData25717 : TypedTerm cData25709 cData4 :=
  (.fst cData25716)

def cData25718 : TypedTerm cData25709 cData4 :=
  (.star cData25717)

def cData25719 : TypedTerm cData25709 cData4 :=
  (.mul cData25715 cData25718)

def cData25720 : TypedTerm cData25709 cData4 :=
  (.snd cData25714)

def cData25721 : TypedTerm cData25709 cData4 :=
  (.snd cData25716)

def cData25722 : TypedTerm cData25709 cData4 :=
  (.star cData25721)

def cData25723 : TypedTerm cData25709 cData4 :=
  (.mul cData25720 cData25722)

def cData25724 : TypedTerm cData25709 cData4 :=
  (.add cData25719 cData25723)

def cData25725 : TypedTerm cData25709 cData4 :=
  (.add cData25713 cData25724)

def cData25726 : TypedTerm cData25709 cData4 :=
  (.mul cData25725 cData25725)

def cData25727 : TypedTerm cData25709 cData4 :=
  (.mul cData25726 cData25725)

def cData25728 : TypedTerm cData25709 cData4 :=
  (.neg cData25724)

def cData25729 : TypedTerm cData25709 cData4 :=
  (.add cData25713 cData25728)

def cData25730 : TypedTerm cData25709 cData4 :=
  (.mul cData25729 cData25729)

def cData25731 : TypedTerm cData25709 cData4 :=
  (.mul cData25730 cData25729)

def cData25732 : TypedTerm cData25709 cData4 :=
  (.inv cData25731)

def cData25733 : TypedTerm cData25709 cData4 :=
  (.ite cData25712 cData25727 cData25732)

def cData25734 : TypedTerm cData25709 cData4 :=
  (.mul cData25711 cData25733)

def cData25735 : TypedTerm cData25707 cData4 :=
  (.sum cData25708 cData25734)

def cData25736 : TypedTerm cData25700 cData6 :=
  (.lam cData25735)

def cData25737 : TypedFormula cData25700 :=
  (.eq cData25706 cData25736)

def cData25738 : List Ty :=
  [cData5, cData5, cData16, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25739 : TypedTerm cData25738 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData25740 : TypedTerm cData25738 cData7 :=
  (.fst cData25739)

def cData25741 : TypedTerm cData25738 cData11 :=
  (.snd cData25739)

def cData25742 : TypedTerm cData25738 cData10 :=
  (.snd cData25741)

def cData25743 : TypedTerm cData25738 cData5 :=
  (.fst cData25742)

def cData25744 : TypedTerm cData25738 cData4 :=
  (.fst cData25743)

def cData25745 : TypedTerm cData25738 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData25746 : TypedTerm cData25738 cData4 :=
  (.fst cData25745)

def cData25747 : TypedTerm cData25738 cData4 :=
  (.star cData25746)

def cData25748 : TypedTerm cData25738 cData4 :=
  (.mul cData25744 cData25747)

def cData25749 : TypedTerm cData25738 cData4 :=
  (.star cData25744)

def cData25750 : TypedTerm cData25738 cData4 :=
  (.mul cData25746 cData25749)

def cData25751 : TypedTerm cData25738 cData4 :=
  (.neg cData25750)

def cData25752 : TypedTerm cData25738 cData4 :=
  (.add cData25748 cData25751)

def cData25753 : TypedTerm cData25738 cData4 :=
  (.snd cData25743)

def cData25754 : TypedTerm cData25738 cData4 :=
  (.snd cData25745)

def cData25755 : TypedTerm cData25738 cData4 :=
  (.star cData25754)

def cData25756 : TypedTerm cData25738 cData4 :=
  (.mul cData25753 cData25755)

def cData25757 : TypedTerm cData25738 cData4 :=
  (.star cData25753)

def cData25758 : TypedTerm cData25738 cData4 :=
  (.mul cData25754 cData25757)

def cData25759 : TypedTerm cData25738 cData4 :=
  (.neg cData25758)

def cData25760 : TypedTerm cData25738 cData4 :=
  (.add cData25756 cData25759)

def cData25761 : TypedTerm cData25738 cData4 :=
  (.add cData25752 cData25760)

def cData25762 : TypedTerm cData25738 cData4 :=
  (.add cData25752 cData25761)

def cData25763 : TypedTerm cData25738 cData5 :=
  (.bound (.succ .zero))

def cData25764 : TypedTerm cData25738 cData4 :=
  (.fst cData25763)

def cData25765 : TypedTerm cData25738 cData4 :=
  (.mul cData25762 cData25764)

def cData25766 : TypedTerm cData25738 cData4 :=
  (.mul cData25744 cData25755)

def cData25767 : TypedTerm cData25738 cData4 :=
  (.mul cData25746 cData25757)

def cData25768 : TypedTerm cData25738 cData4 :=
  (.neg cData25767)

def cData25769 : TypedTerm cData25738 cData4 :=
  (.add cData25766 cData25768)

def cData25770 : TypedTerm cData25738 cData4 :=
  (.snd cData25763)

def cData25771 : TypedTerm cData25738 cData4 :=
  (.mul cData25769 cData25770)

def cData25772 : TypedTerm cData25738 cData4 :=
  (.add cData25765 cData25771)

def cData25773 : TypedTerm cData25738 cData4 :=
  (.mul cData25753 cData25747)

def cData25774 : TypedTerm cData25738 cData4 :=
  (.mul cData25754 cData25749)

def cData25775 : TypedTerm cData25738 cData4 :=
  (.neg cData25774)

def cData25776 : TypedTerm cData25738 cData4 :=
  (.add cData25773 cData25775)

def cData25777 : TypedTerm cData25738 cData4 :=
  (.mul cData25776 cData25764)

def cData25778 : TypedTerm cData25738 cData4 :=
  (.add cData25760 cData25761)

def cData25779 : TypedTerm cData25738 cData4 :=
  (.mul cData25778 cData25770)

def cData25780 : TypedTerm cData25738 cData4 :=
  (.add cData25777 cData25779)

def cData25781 : TypedTerm cData25738 cData5 :=
  (.pair cData25772 cData25780)

def cData25782 : TypedTerm cData25738 cData6 :=
  (.app cData25740 cData25781)

def cData25783 : TypedTerm cData25738 cData5 :=
  (.bound .zero)

def cData25784 : TypedTerm cData25738 cData4 :=
  (.fst cData25783)

def cData25785 : TypedTerm cData25738 cData4 :=
  (.mul cData25762 cData25784)

def cData25786 : TypedTerm cData25738 cData4 :=
  (.snd cData25783)

def cData25787 : TypedTerm cData25738 cData4 :=
  (.mul cData25769 cData25786)

def cData25788 : TypedTerm cData25738 cData4 :=
  (.add cData25785 cData25787)

def cData25789 : TypedTerm cData25738 cData4 :=
  (.mul cData25776 cData25784)

def cData25790 : TypedTerm cData25738 cData4 :=
  (.mul cData25778 cData25786)

def cData25791 : TypedTerm cData25738 cData4 :=
  (.add cData25789 cData25790)

def cData25792 : TypedTerm cData25738 cData5 :=
  (.pair cData25788 cData25791)

def cData25793 : TypedTerm cData25738 cData4 :=
  (.app cData25782 cData25792)

def cData25794 : TypedTerm cData25707 cData6 :=
  (.lam cData25793)

def cData25795 : TypedTerm cData25700 cData7 :=
  (.lam cData25794)

def cData25796 : TypedTerm cData25700 cData4 :=
  (.fst cData25702)

def cData25797 : TypedTerm cData25700 cData5 :=
  (.fst cData25703)

def cData25798 : TypedTerm cData25700 cData4 :=
  (.fst cData25797)

def cData25799 : TypedTerm cData25700 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData25800 : TypedTerm cData25700 cData4 :=
  (.fst cData25799)

def cData25801 : TypedTerm cData25700 cData4 :=
  (.star cData25800)

def cData25802 : TypedTerm cData25700 cData4 :=
  (.mul cData25798 cData25801)

def cData25803 : TypedTerm cData25700 cData4 :=
  (.star cData25798)

def cData25804 : TypedTerm cData25700 cData4 :=
  (.mul cData25800 cData25803)

def cData25805 : TypedTerm cData25700 cData4 :=
  (.neg cData25804)

def cData25806 : TypedTerm cData25700 cData4 :=
  (.add cData25802 cData25805)

def cData25807 : TypedTerm cData25700 cData4 :=
  (.snd cData25797)

def cData25808 : TypedTerm cData25700 cData4 :=
  (.snd cData25799)

def cData25809 : TypedTerm cData25700 cData4 :=
  (.star cData25808)

def cData25810 : TypedTerm cData25700 cData4 :=
  (.mul cData25807 cData25809)

def cData25811 : TypedTerm cData25700 cData4 :=
  (.star cData25807)

def cData25812 : TypedTerm cData25700 cData4 :=
  (.mul cData25808 cData25811)

def cData25813 : TypedTerm cData25700 cData4 :=
  (.neg cData25812)

def cData25814 : TypedTerm cData25700 cData4 :=
  (.add cData25810 cData25813)

def cData25815 : TypedTerm cData25700 cData4 :=
  (.add cData25806 cData25814)

def cData25816 : TypedTerm cData25700 cData4 :=
  (.add cData25806 cData25815)

def cData25817 : TypedTerm cData25700 cData4 :=
  (.mul cData25816 cData25798)

def cData25818 : TypedTerm cData25700 cData4 :=
  (.mul cData25798 cData25809)

def cData25819 : TypedTerm cData25700 cData4 :=
  (.mul cData25800 cData25811)

def cData25820 : TypedTerm cData25700 cData4 :=
  (.neg cData25819)

def cData25821 : TypedTerm cData25700 cData4 :=
  (.add cData25818 cData25820)

def cData25822 : TypedTerm cData25700 cData4 :=
  (.mul cData25821 cData25807)

def cData25823 : TypedTerm cData25700 cData4 :=
  (.add cData25817 cData25822)

def cData25824 : TypedTerm cData25700 cData4 :=
  (.mul cData25807 cData25801)

def cData25825 : TypedTerm cData25700 cData4 :=
  (.mul cData25808 cData25803)

def cData25826 : TypedTerm cData25700 cData4 :=
  (.neg cData25825)

def cData25827 : TypedTerm cData25700 cData4 :=
  (.add cData25824 cData25826)

def cData25828 : TypedTerm cData25700 cData4 :=
  (.mul cData25827 cData25798)

def cData25829 : TypedTerm cData25700 cData4 :=
  (.add cData25814 cData25815)

def cData25830 : TypedTerm cData25700 cData4 :=
  (.mul cData25829 cData25807)

def cData25831 : TypedTerm cData25700 cData4 :=
  (.add cData25828 cData25830)

def cData25832 : TypedTerm cData25700 cData5 :=
  (.pair cData25823 cData25831)

def cData25833 : List Ty :=
  [cData8, cData16, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25834 : List Ty :=
  [cData5, cData8, cData16, cData8, cData5, cData5, cData12, cData105, cData5, cData12, cData2]

def cData25835 : TypedTerm cData25834 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData25836 : TypedTerm cData25834 cData11 :=
  (.snd cData25835)

def cData25837 : TypedTerm cData25834 cData10 :=
  (.snd cData25836)

def cData25838 : TypedTerm cData25834 cData9 :=
  (.snd cData25837)

def cData25839 : TypedTerm cData25834 cData8 :=
  (.bound (.succ .zero))

def cData25840 : TypedTerm cData25834 cData6 :=
  (.app cData25838 cData25839)

def cData25841 : TypedTerm cData25834 cData5 :=
  (.fst cData25837)

def cData25842 : TypedTerm cData25834 cData4 :=
  (.fst cData25841)

def cData25843 : TypedTerm cData25834 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData25844 : TypedTerm cData25834 cData4 :=
  (.fst cData25843)

def cData25845 : TypedTerm cData25834 cData4 :=
  (.star cData25844)

def cData25846 : TypedTerm cData25834 cData4 :=
  (.mul cData25842 cData25845)

def cData25847 : TypedTerm cData25834 cData4 :=
  (.star cData25842)

def cData25848 : TypedTerm cData25834 cData4 :=
  (.mul cData25844 cData25847)

def cData25849 : TypedTerm cData25834 cData4 :=
  (.neg cData25848)

def cData25850 : TypedTerm cData25834 cData4 :=
  (.add cData25846 cData25849)

def cData25851 : TypedTerm cData25834 cData4 :=
  (.snd cData25841)

def cData25852 : TypedTerm cData25834 cData4 :=
  (.snd cData25843)

def cData25853 : TypedTerm cData25834 cData4 :=
  (.star cData25852)

def cData25854 : TypedTerm cData25834 cData4 :=
  (.mul cData25851 cData25853)

def cData25855 : TypedTerm cData25834 cData4 :=
  (.star cData25851)

def cData25856 : TypedTerm cData25834 cData4 :=
  (.mul cData25852 cData25855)

def cData25857 : TypedTerm cData25834 cData4 :=
  (.neg cData25856)

def cData25858 : TypedTerm cData25834 cData4 :=
  (.add cData25854 cData25857)

def cData25859 : TypedTerm cData25834 cData4 :=
  (.add cData25850 cData25858)

def cData25860 : TypedTerm cData25834 cData4 :=
  (.add cData25850 cData25859)

def cData25861 : TypedTerm cData25834 cData4 :=
  (.star cData25860)

def cData25862 : TypedTerm cData25834 cData5 :=
  (.bound .zero)

def cData25863 : TypedTerm cData25834 cData4 :=
  (.fst cData25862)

def cData25864 : TypedTerm cData25834 cData4 :=
  (.mul cData25861 cData25863)

def cData25865 : TypedTerm cData25834 cData4 :=
  (.mul cData25851 cData25845)

def cData25866 : TypedTerm cData25834 cData4 :=
  (.mul cData25852 cData25847)

def cData25867 : TypedTerm cData25834 cData4 :=
  (.neg cData25866)

def cData25868 : TypedTerm cData25834 cData4 :=
  (.add cData25865 cData25867)

def cData25869 : TypedTerm cData25834 cData4 :=
  (.star cData25868)

def cData25870 : TypedTerm cData25834 cData4 :=
  (.snd cData25862)

def cData25871 : TypedTerm cData25834 cData4 :=
  (.mul cData25869 cData25870)

def cData25872 : TypedTerm cData25834 cData4 :=
  (.add cData25864 cData25871)

def cData25873 : TypedTerm cData25834 cData4 :=
  (.mul cData25842 cData25853)

def cData25874 : TypedTerm cData25834 cData4 :=
  (.mul cData25844 cData25855)

def cData25875 : TypedTerm cData25834 cData4 :=
  (.neg cData25874)

def cData25876 : TypedTerm cData25834 cData4 :=
  (.add cData25873 cData25875)

def cData25877 : TypedTerm cData25834 cData4 :=
  (.star cData25876)

def cData25878 : TypedTerm cData25834 cData4 :=
  (.mul cData25877 cData25863)

def cData25879 : TypedTerm cData25834 cData4 :=
  (.add cData25858 cData25859)

def cData25880 : TypedTerm cData25834 cData4 :=
  (.star cData25879)

def cData25881 : TypedTerm cData25834 cData4 :=
  (.mul cData25880 cData25870)

def cData25882 : TypedTerm cData25834 cData4 :=
  (.add cData25878 cData25881)

def cData25883 : TypedTerm cData25834 cData5 :=
  (.pair cData25872 cData25882)

def cData25884 : TypedTerm cData25834 cData4 :=
  (.app cData25840 cData25883)

def cData25885 : TypedTerm cData25833 cData6 :=
  (.lam cData25884)

def cData25886 : TypedTerm cData25700 cData9 :=
  (.lam cData25885)

def cData25887 : TypedTerm cData25700 cData10 :=
  (.pair cData25832 cData25886)

def cData25888 : TypedTerm cData25700 cData11 :=
  (.pair cData25796 cData25887)

def cData25889 : TypedTerm cData25700 cData12 :=
  (.pair cData25795 cData25888)

def cData25890 : TypedTerm cData25700 cData105 :=
  (.pair cData25795 cData25889)

def cData25891 : TypedTerm cData25700 cData12 :=
  (.snd cData25890)

def cData25892 : TypedTerm cData25700 cData11 :=
  (.snd cData25891)

def cData25893 : TypedTerm cData25700 cData10 :=
  (.snd cData25892)

def cData25894 : TypedTerm cData25700 cData9 :=
  (.snd cData25893)

def cData25895 : TypedTerm cData25700 cData6 :=
  (.app cData25894 cData25705)

def cData25896 : TypedTerm cData25709 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData25897 : TypedTerm cData25709 cData11 :=
  (.snd cData25896)

def cData25898 : TypedTerm cData25709 cData10 :=
  (.snd cData25897)

def cData25899 : TypedTerm cData25709 cData5 :=
  (.fst cData25898)

def cData25900 : TypedTerm cData25709 cData4 :=
  (.fst cData25899)

def cData25901 : TypedTerm cData25709 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25902 : TypedTerm cData25709 cData4 :=
  (.fst cData25901)

def cData25903 : TypedTerm cData25709 cData4 :=
  (.star cData25902)

def cData25904 : TypedTerm cData25709 cData4 :=
  (.mul cData25900 cData25903)

def cData25905 : TypedTerm cData25709 cData4 :=
  (.star cData25900)

def cData25906 : TypedTerm cData25709 cData4 :=
  (.mul cData25902 cData25905)

def cData25907 : TypedTerm cData25709 cData4 :=
  (.neg cData25906)

def cData25908 : TypedTerm cData25709 cData4 :=
  (.add cData25904 cData25907)

def cData25909 : TypedTerm cData25709 cData4 :=
  (.snd cData25899)

def cData25910 : TypedTerm cData25709 cData4 :=
  (.snd cData25901)

def cData25911 : TypedTerm cData25709 cData4 :=
  (.star cData25910)

def cData25912 : TypedTerm cData25709 cData4 :=
  (.mul cData25909 cData25911)

def cData25913 : TypedTerm cData25709 cData4 :=
  (.star cData25909)

def cData25914 : TypedTerm cData25709 cData4 :=
  (.mul cData25910 cData25913)

def cData25915 : TypedTerm cData25709 cData4 :=
  (.neg cData25914)

def cData25916 : TypedTerm cData25709 cData4 :=
  (.add cData25912 cData25915)

def cData25917 : TypedTerm cData25709 cData4 :=
  (.add cData25908 cData25916)

def cData25918 : TypedTerm cData25709 cData4 :=
  (.add cData25908 cData25917)

def cData25919 : TypedTerm cData25709 cData4 :=
  (.mul cData25918 cData25717)

def cData25920 : TypedTerm cData25709 cData4 :=
  (.mul cData25900 cData25911)

def cData25921 : TypedTerm cData25709 cData4 :=
  (.mul cData25902 cData25913)

def cData25922 : TypedTerm cData25709 cData4 :=
  (.neg cData25921)

def cData25923 : TypedTerm cData25709 cData4 :=
  (.add cData25920 cData25922)

def cData25924 : TypedTerm cData25709 cData4 :=
  (.mul cData25923 cData25721)

def cData25925 : TypedTerm cData25709 cData4 :=
  (.add cData25919 cData25924)

def cData25926 : TypedTerm cData25709 cData4 :=
  (.mul cData25909 cData25903)

def cData25927 : TypedTerm cData25709 cData4 :=
  (.mul cData25910 cData25905)

def cData25928 : TypedTerm cData25709 cData4 :=
  (.neg cData25927)

def cData25929 : TypedTerm cData25709 cData4 :=
  (.add cData25926 cData25928)

def cData25930 : TypedTerm cData25709 cData4 :=
  (.mul cData25929 cData25717)

def cData25931 : TypedTerm cData25709 cData4 :=
  (.add cData25916 cData25917)

def cData25932 : TypedTerm cData25709 cData4 :=
  (.mul cData25931 cData25721)

def cData25933 : TypedTerm cData25709 cData4 :=
  (.add cData25930 cData25932)

def cData25934 : TypedTerm cData25709 cData5 :=
  (.pair cData25925 cData25933)

def cData25935 : TypedTerm cData25709 cData4 :=
  (.fst cData25934)

def cData25936 : TypedTerm cData25709 cData4 :=
  (.star cData25935)

def cData25937 : TypedTerm cData25709 cData4 :=
  (.mul cData25715 cData25936)

def cData25938 : TypedTerm cData25709 cData4 :=
  (.snd cData25934)

def cData25939 : TypedTerm cData25709 cData4 :=
  (.star cData25938)

def cData25940 : TypedTerm cData25709 cData4 :=
  (.mul cData25720 cData25939)

def cData25941 : TypedTerm cData25709 cData4 :=
  (.add cData25937 cData25940)

def cData25942 : TypedTerm cData25709 cData4 :=
  (.add cData25713 cData25941)

def cData25943 : TypedTerm cData25709 cData4 :=
  (.mul cData25942 cData25942)

def cData25944 : TypedTerm cData25709 cData4 :=
  (.mul cData25943 cData25942)

def cData25945 : TypedTerm cData25709 cData4 :=
  (.neg cData25941)

def cData25946 : TypedTerm cData25709 cData4 :=
  (.add cData25713 cData25945)

def cData25947 : TypedTerm cData25709 cData4 :=
  (.mul cData25946 cData25946)

def cData25948 : TypedTerm cData25709 cData4 :=
  (.mul cData25947 cData25946)

def cData25949 : TypedTerm cData25709 cData4 :=
  (.inv cData25948)

def cData25950 : TypedTerm cData25709 cData4 :=
  (.ite cData25712 cData25944 cData25949)

def cData25951 : TypedTerm cData25709 cData4 :=
  (.mul cData25711 cData25950)

def cData25952 : TypedTerm cData25707 cData4 :=
  (.sum cData25708 cData25951)

def cData25953 : TypedTerm cData25700 cData6 :=
  (.lam cData25952)

def cData25954 : TypedFormula cData25700 :=
  (.eq cData25895 cData25953)

def cData25955 : TypedFormula cData25700 :=
  (.imp cData25737 cData25954)

def cData25956 : TypedFormula cData25561 :=
  (.all cData16 cData25955)

def cData25957 : TypedFormula cData25229 :=
  (.all cData8 cData25956)

def cData25958 : TypedFormula cData25229 :=
  (.conj cData25699 cData25957)

def cData25959 : TypedFormula cData25229 :=
  (.conj cData25668 cData25958)

def cData25960 : TypedFormula cData25229 :=
  (.conj cData25665 cData25959)

def cData25961 : TypedFormula cData25229 :=
  (.conj cData25662 cData25960)

def cData25962 : TypedFormula cData25229 :=
  (.conj cData25471 cData25961)

def cData25963 : TypedFormula cData12394 :=
  (.ex cData5 cData25962)

def cData25964 : TypedFormula cData12394 :=
  (.conj cData25273 cData25963)

def cData25965 : TypedFormula cData12394 :=
  (.conj cData25448 cData25964)

def cData25966 : TypedFormula cData12394 :=
  (.imp cData25287 cData25965)

def cData25967 : TypedFormula cData12394 :=
  (.imp cData25273 cData25966)

def cData25968 : TypedFormula cData12394 :=
  (.imp cData25226 cData25967)

def cData25969 : TypedFormula cData12393 :=
  (.all cData5 cData25968)

def cData25970 : TypedFormula cData1330 :=
  (.all cData12 cData25969)

def cData25971 : TypedTerm cData13741 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData25972 : TypedTerm cData13741 cData11 :=
  (.snd cData25971)

def cData25973 : TypedTerm cData13741 cData10 :=
  (.snd cData25972)

def cData25974 : TypedTerm cData13741 cData9 :=
  (.snd cData25973)

def cData25975 : TypedTerm cData13741 cData6 :=
  (.app cData25974 cData13746)

def cData25976 : TypedTerm cData13750 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData25977 : TypedTerm cData13750 cData4 :=
  (.ite cData25976 cData13768 cData13773)

def cData25978 : TypedTerm cData13750 cData4 :=
  (.mul cData13752 cData25977)

def cData25979 : TypedTerm cData13748 cData4 :=
  (.sum cData13749 cData25978)

def cData25980 : TypedTerm cData13741 cData6 :=
  (.lam cData25979)

def cData25981 : TypedFormula cData13741 :=
  (.eq cData25975 cData25980)

def cData25982 : TypedFormula cData13740 :=
  (.ex cData16 cData25981)

def cData25983 : TypedFormula cData12786 :=
  (.all cData8 cData25982)

def cData25984 : TypedTerm cData12786 cData12 :=
  (.bound (.succ .zero))

def cData25985 : TypedTerm cData12786 cData7 :=
  (.fst cData25984)

def cData25986 : TypedTerm cData13644 cData2 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData25987 : TypedTerm cData13644 cData4 :=
  (.ite cData25986 cData13897 cData13902)

def cData25988 : TypedTerm cData13575 cData6 :=
  (.lam cData25987)

def cData25989 : TypedTerm cData12786 cData7 :=
  (.lam cData25988)

def cData25990 : TypedFormula cData12786 :=
  (.eq cData25985 cData25989)

def cData25991 : TypedTerm cData12786 cData11 :=
  (.snd cData25984)

def cData25992 : TypedTerm cData12786 cData4 :=
  (.fst cData25991)

def cData25993 : TypedTerm cData12786 cData4 :=
  (.star cData25992)

def cData25994 : TypedTerm cData12786 cData4 :=
  (.mul cData25993 cData25992)

def cData25995 : TypedFormula cData12786 :=
  (.eq cData25994 cData13909)

def cData25996 : TypedTerm cData12786 cData10 :=
  (.snd cData25991)

def cData25997 : TypedTerm cData12786 cData5 :=
  (.fst cData25996)

def cData25998 : TypedTerm cData12786 cData4 :=
  (.fst cData25997)

def cData25999 : TypedTerm cData12786 cData4 :=
  (.star cData25998)

def cData26000 : TypedTerm cData12786 cData4 :=
  (.mul cData25999 cData25998)

def cData26001 : TypedTerm cData12786 cData4 :=
  (.snd cData25997)

def cData26002 : TypedTerm cData12786 cData4 :=
  (.star cData26001)

def cData26003 : TypedTerm cData12786 cData4 :=
  (.mul cData26002 cData26001)

def cData26004 : TypedTerm cData12786 cData4 :=
  (.add cData26000 cData26003)

def cData26005 : TypedFormula cData12786 :=
  (.eq cData26004 cData13909)

def cData26006 : TypedFormula cData12786 :=
  (.conj cData25995 cData26005)

def cData26007 : TypedFormula cData12786 :=
  (.conj cData25990 cData26006)

def cData26008 : TypedTerm cData12786 cData4 :=
  (.mul cData25999 cData13626)

def cData26009 : TypedTerm cData12786 cData4 :=
  (.mul cData26002 cData13630)

def cData26010 : TypedTerm cData12786 cData4 :=
  (.add cData26008 cData26009)

def cData26011 : TypedFormula cData12786 :=
  (.eq cData26010 cData13633)

def cData26012 : TypedTerm cData12786 cData4 :=
  (.mul cData25998 cData13630)

def cData26013 : TypedTerm cData12786 cData4 :=
  (.mul cData26001 cData13626)

def cData26014 : TypedTerm cData12786 cData4 :=
  (.neg cData26013)

def cData26015 : TypedTerm cData12786 cData4 :=
  (.add cData26012 cData26014)

def cData26016 : TypedFormula cData12786 :=
  (.eq cData26015 cData25992)

def cData26017 : TypedFormula cData12786 :=
  (.conj cData26011 cData26016)

def cData26018 : List Ty :=
  [cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26019 : TypedTerm cData26018 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData26020 : TypedTerm cData26018 cData7 :=
  (.fst cData26019)

def cData26021 : TypedTerm cData26018 cData11 :=
  (.snd cData26019)

def cData26022 : TypedTerm cData26018 cData10 :=
  (.snd cData26021)

def cData26023 : TypedTerm cData26018 cData5 :=
  (.fst cData26022)

def cData26024 : TypedTerm cData26018 cData4 :=
  (.fst cData26023)

def cData26025 : TypedTerm cData26018 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26026 : TypedTerm cData26018 cData4 :=
  (.fst cData26025)

def cData26027 : TypedTerm cData26018 cData4 :=
  (.star cData26026)

def cData26028 : TypedTerm cData26018 cData4 :=
  (.mul cData26024 cData26027)

def cData26029 : TypedTerm cData26018 cData4 :=
  (.star cData26024)

def cData26030 : TypedTerm cData26018 cData4 :=
  (.mul cData26026 cData26029)

def cData26031 : TypedTerm cData26018 cData4 :=
  (.neg cData26030)

def cData26032 : TypedTerm cData26018 cData4 :=
  (.add cData26028 cData26031)

def cData26033 : TypedTerm cData26018 cData4 :=
  (.snd cData26023)

def cData26034 : TypedTerm cData26018 cData4 :=
  (.snd cData26025)

def cData26035 : TypedTerm cData26018 cData4 :=
  (.star cData26034)

def cData26036 : TypedTerm cData26018 cData4 :=
  (.mul cData26033 cData26035)

def cData26037 : TypedTerm cData26018 cData4 :=
  (.star cData26033)

def cData26038 : TypedTerm cData26018 cData4 :=
  (.mul cData26034 cData26037)

def cData26039 : TypedTerm cData26018 cData4 :=
  (.neg cData26038)

def cData26040 : TypedTerm cData26018 cData4 :=
  (.add cData26036 cData26039)

def cData26041 : TypedTerm cData26018 cData4 :=
  (.add cData26032 cData26040)

def cData26042 : TypedTerm cData26018 cData4 :=
  (.add cData26032 cData26041)

def cData26043 : TypedTerm cData26018 cData5 :=
  (.bound (.succ .zero))

def cData26044 : TypedTerm cData26018 cData4 :=
  (.fst cData26043)

def cData26045 : TypedTerm cData26018 cData4 :=
  (.mul cData26042 cData26044)

def cData26046 : TypedTerm cData26018 cData4 :=
  (.mul cData26024 cData26035)

def cData26047 : TypedTerm cData26018 cData4 :=
  (.mul cData26026 cData26037)

def cData26048 : TypedTerm cData26018 cData4 :=
  (.neg cData26047)

def cData26049 : TypedTerm cData26018 cData4 :=
  (.add cData26046 cData26048)

def cData26050 : TypedTerm cData26018 cData4 :=
  (.snd cData26043)

def cData26051 : TypedTerm cData26018 cData4 :=
  (.mul cData26049 cData26050)

def cData26052 : TypedTerm cData26018 cData4 :=
  (.add cData26045 cData26051)

def cData26053 : TypedTerm cData26018 cData4 :=
  (.mul cData26033 cData26027)

def cData26054 : TypedTerm cData26018 cData4 :=
  (.mul cData26034 cData26029)

def cData26055 : TypedTerm cData26018 cData4 :=
  (.neg cData26054)

def cData26056 : TypedTerm cData26018 cData4 :=
  (.add cData26053 cData26055)

def cData26057 : TypedTerm cData26018 cData4 :=
  (.mul cData26056 cData26044)

def cData26058 : TypedTerm cData26018 cData4 :=
  (.add cData26040 cData26041)

def cData26059 : TypedTerm cData26018 cData4 :=
  (.mul cData26058 cData26050)

def cData26060 : TypedTerm cData26018 cData4 :=
  (.add cData26057 cData26059)

def cData26061 : TypedTerm cData26018 cData5 :=
  (.pair cData26052 cData26060)

def cData26062 : TypedTerm cData26018 cData6 :=
  (.app cData26020 cData26061)

def cData26063 : TypedTerm cData26018 cData5 :=
  (.bound .zero)

def cData26064 : TypedTerm cData26018 cData4 :=
  (.fst cData26063)

def cData26065 : TypedTerm cData26018 cData4 :=
  (.mul cData26042 cData26064)

def cData26066 : TypedTerm cData26018 cData4 :=
  (.snd cData26063)

def cData26067 : TypedTerm cData26018 cData4 :=
  (.mul cData26049 cData26066)

def cData26068 : TypedTerm cData26018 cData4 :=
  (.add cData26065 cData26067)

def cData26069 : TypedTerm cData26018 cData4 :=
  (.mul cData26056 cData26064)

def cData26070 : TypedTerm cData26018 cData4 :=
  (.mul cData26058 cData26066)

def cData26071 : TypedTerm cData26018 cData4 :=
  (.add cData26069 cData26070)

def cData26072 : TypedTerm cData26018 cData5 :=
  (.pair cData26068 cData26071)

def cData26073 : TypedTerm cData26018 cData4 :=
  (.app cData26062 cData26072)

def cData26074 : TypedTerm cData13748 cData6 :=
  (.lam cData26073)

def cData26075 : TypedTerm cData13741 cData7 :=
  (.lam cData26074)

def cData26076 : TypedTerm cData13741 cData4 :=
  (.fst cData25972)

def cData26077 : TypedTerm cData13741 cData5 :=
  (.fst cData25973)

def cData26078 : TypedTerm cData13741 cData4 :=
  (.fst cData26077)

def cData26079 : TypedTerm cData13741 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData26080 : TypedTerm cData13741 cData4 :=
  (.fst cData26079)

def cData26081 : TypedTerm cData13741 cData4 :=
  (.star cData26080)

def cData26082 : TypedTerm cData13741 cData4 :=
  (.mul cData26078 cData26081)

def cData26083 : TypedTerm cData13741 cData4 :=
  (.star cData26078)

def cData26084 : TypedTerm cData13741 cData4 :=
  (.mul cData26080 cData26083)

def cData26085 : TypedTerm cData13741 cData4 :=
  (.neg cData26084)

def cData26086 : TypedTerm cData13741 cData4 :=
  (.add cData26082 cData26085)

def cData26087 : TypedTerm cData13741 cData4 :=
  (.snd cData26077)

def cData26088 : TypedTerm cData13741 cData4 :=
  (.snd cData26079)

def cData26089 : TypedTerm cData13741 cData4 :=
  (.star cData26088)

def cData26090 : TypedTerm cData13741 cData4 :=
  (.mul cData26087 cData26089)

def cData26091 : TypedTerm cData13741 cData4 :=
  (.star cData26087)

def cData26092 : TypedTerm cData13741 cData4 :=
  (.mul cData26088 cData26091)

def cData26093 : TypedTerm cData13741 cData4 :=
  (.neg cData26092)

def cData26094 : TypedTerm cData13741 cData4 :=
  (.add cData26090 cData26093)

def cData26095 : TypedTerm cData13741 cData4 :=
  (.add cData26086 cData26094)

def cData26096 : TypedTerm cData13741 cData4 :=
  (.add cData26086 cData26095)

def cData26097 : TypedTerm cData13741 cData4 :=
  (.mul cData26096 cData26078)

def cData26098 : TypedTerm cData13741 cData4 :=
  (.mul cData26078 cData26089)

def cData26099 : TypedTerm cData13741 cData4 :=
  (.mul cData26080 cData26091)

def cData26100 : TypedTerm cData13741 cData4 :=
  (.neg cData26099)

def cData26101 : TypedTerm cData13741 cData4 :=
  (.add cData26098 cData26100)

def cData26102 : TypedTerm cData13741 cData4 :=
  (.mul cData26101 cData26087)

def cData26103 : TypedTerm cData13741 cData4 :=
  (.add cData26097 cData26102)

def cData26104 : TypedTerm cData13741 cData4 :=
  (.mul cData26087 cData26081)

def cData26105 : TypedTerm cData13741 cData4 :=
  (.mul cData26088 cData26083)

def cData26106 : TypedTerm cData13741 cData4 :=
  (.neg cData26105)

def cData26107 : TypedTerm cData13741 cData4 :=
  (.add cData26104 cData26106)

def cData26108 : TypedTerm cData13741 cData4 :=
  (.mul cData26107 cData26078)

def cData26109 : TypedTerm cData13741 cData4 :=
  (.add cData26094 cData26095)

def cData26110 : TypedTerm cData13741 cData4 :=
  (.mul cData26109 cData26087)

def cData26111 : TypedTerm cData13741 cData4 :=
  (.add cData26108 cData26110)

def cData26112 : TypedTerm cData13741 cData5 :=
  (.pair cData26103 cData26111)

def cData26113 : List Ty :=
  [cData8, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26114 : List Ty :=
  [cData5, cData8, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26115 : TypedTerm cData26114 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData26116 : TypedTerm cData26114 cData11 :=
  (.snd cData26115)

def cData26117 : TypedTerm cData26114 cData10 :=
  (.snd cData26116)

def cData26118 : TypedTerm cData26114 cData9 :=
  (.snd cData26117)

def cData26119 : TypedTerm cData26114 cData8 :=
  (.bound (.succ .zero))

def cData26120 : TypedTerm cData26114 cData6 :=
  (.app cData26118 cData26119)

def cData26121 : TypedTerm cData26114 cData5 :=
  (.fst cData26117)

def cData26122 : TypedTerm cData26114 cData4 :=
  (.fst cData26121)

def cData26123 : TypedTerm cData26114 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26124 : TypedTerm cData26114 cData4 :=
  (.fst cData26123)

def cData26125 : TypedTerm cData26114 cData4 :=
  (.star cData26124)

def cData26126 : TypedTerm cData26114 cData4 :=
  (.mul cData26122 cData26125)

def cData26127 : TypedTerm cData26114 cData4 :=
  (.star cData26122)

def cData26128 : TypedTerm cData26114 cData4 :=
  (.mul cData26124 cData26127)

def cData26129 : TypedTerm cData26114 cData4 :=
  (.neg cData26128)

def cData26130 : TypedTerm cData26114 cData4 :=
  (.add cData26126 cData26129)

def cData26131 : TypedTerm cData26114 cData4 :=
  (.snd cData26121)

def cData26132 : TypedTerm cData26114 cData4 :=
  (.snd cData26123)

def cData26133 : TypedTerm cData26114 cData4 :=
  (.star cData26132)

def cData26134 : TypedTerm cData26114 cData4 :=
  (.mul cData26131 cData26133)

def cData26135 : TypedTerm cData26114 cData4 :=
  (.star cData26131)

def cData26136 : TypedTerm cData26114 cData4 :=
  (.mul cData26132 cData26135)

def cData26137 : TypedTerm cData26114 cData4 :=
  (.neg cData26136)

def cData26138 : TypedTerm cData26114 cData4 :=
  (.add cData26134 cData26137)

def cData26139 : TypedTerm cData26114 cData4 :=
  (.add cData26130 cData26138)

def cData26140 : TypedTerm cData26114 cData4 :=
  (.add cData26130 cData26139)

def cData26141 : TypedTerm cData26114 cData4 :=
  (.star cData26140)

def cData26142 : TypedTerm cData26114 cData5 :=
  (.bound .zero)

def cData26143 : TypedTerm cData26114 cData4 :=
  (.fst cData26142)

def cData26144 : TypedTerm cData26114 cData4 :=
  (.mul cData26141 cData26143)

def cData26145 : TypedTerm cData26114 cData4 :=
  (.mul cData26131 cData26125)

def cData26146 : TypedTerm cData26114 cData4 :=
  (.mul cData26132 cData26127)

def cData26147 : TypedTerm cData26114 cData4 :=
  (.neg cData26146)

def cData26148 : TypedTerm cData26114 cData4 :=
  (.add cData26145 cData26147)

def cData26149 : TypedTerm cData26114 cData4 :=
  (.star cData26148)

def cData26150 : TypedTerm cData26114 cData4 :=
  (.snd cData26142)

def cData26151 : TypedTerm cData26114 cData4 :=
  (.mul cData26149 cData26150)

def cData26152 : TypedTerm cData26114 cData4 :=
  (.add cData26144 cData26151)

def cData26153 : TypedTerm cData26114 cData4 :=
  (.mul cData26122 cData26133)

def cData26154 : TypedTerm cData26114 cData4 :=
  (.mul cData26124 cData26135)

def cData26155 : TypedTerm cData26114 cData4 :=
  (.neg cData26154)

def cData26156 : TypedTerm cData26114 cData4 :=
  (.add cData26153 cData26155)

def cData26157 : TypedTerm cData26114 cData4 :=
  (.star cData26156)

def cData26158 : TypedTerm cData26114 cData4 :=
  (.mul cData26157 cData26143)

def cData26159 : TypedTerm cData26114 cData4 :=
  (.add cData26138 cData26139)

def cData26160 : TypedTerm cData26114 cData4 :=
  (.star cData26159)

def cData26161 : TypedTerm cData26114 cData4 :=
  (.mul cData26160 cData26150)

def cData26162 : TypedTerm cData26114 cData4 :=
  (.add cData26158 cData26161)

def cData26163 : TypedTerm cData26114 cData5 :=
  (.pair cData26152 cData26162)

def cData26164 : TypedTerm cData26114 cData4 :=
  (.app cData26120 cData26163)

def cData26165 : TypedTerm cData26113 cData6 :=
  (.lam cData26164)

def cData26166 : TypedTerm cData13741 cData9 :=
  (.lam cData26165)

def cData26167 : TypedTerm cData13741 cData10 :=
  (.pair cData26112 cData26166)

def cData26168 : TypedTerm cData13741 cData11 :=
  (.pair cData26076 cData26167)

def cData26169 : TypedTerm cData13741 cData12 :=
  (.pair cData26075 cData26168)

def cData26170 : TypedTerm cData13741 cData105 :=
  (.pair cData26075 cData26169)

def cData26171 : TypedTerm cData13741 cData12 :=
  (.snd cData26170)

def cData26172 : TypedTerm cData13741 cData11 :=
  (.snd cData26171)

def cData26173 : TypedTerm cData13741 cData10 :=
  (.snd cData26172)

def cData26174 : TypedTerm cData13741 cData9 :=
  (.snd cData26173)

def cData26175 : TypedTerm cData13741 cData6 :=
  (.app cData26174 cData13746)

def cData26176 : TypedFormula cData13741 :=
  (.eq cData26175 cData25980)

def cData26177 : TypedFormula cData13740 :=
  (.ex cData16 cData26176)

def cData26178 : TypedFormula cData12786 :=
  (.all cData8 cData26177)

def cData26179 : TypedTerm cData13575 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData26180 : TypedTerm cData13575 cData11 :=
  (.snd cData26179)

def cData26181 : TypedTerm cData13575 cData10 :=
  (.snd cData26180)

def cData26182 : TypedTerm cData13575 cData5 :=
  (.fst cData26181)

def cData26183 : TypedTerm cData13575 cData4 :=
  (.fst cData26182)

def cData26184 : TypedTerm cData13575 cData4 :=
  (.star cData26183)

def cData26185 : TypedTerm cData13575 cData4 :=
  (.mul cData26184 cData13581)

def cData26186 : TypedTerm cData13575 cData4 :=
  (.snd cData26182)

def cData26187 : TypedTerm cData13575 cData4 :=
  (.star cData26186)

def cData26188 : TypedTerm cData13575 cData4 :=
  (.mul cData26187 cData13585)

def cData26189 : TypedTerm cData13575 cData4 :=
  (.add cData26185 cData26188)

def cData26190 : TypedFormula cData13575 :=
  (.eq cData26189 cData13928)

def cData26191 : TypedTerm cData13575 cData4 :=
  (.mul cData26183 cData13585)

def cData26192 : TypedTerm cData13575 cData4 :=
  (.mul cData26186 cData13581)

def cData26193 : TypedTerm cData13575 cData4 :=
  (.neg cData26192)

def cData26194 : TypedTerm cData13575 cData4 :=
  (.add cData26191 cData26193)

def cData26195 : TypedTerm cData13575 cData4 :=
  (.fst cData26180)

def cData26196 : TypedFormula cData13575 :=
  (.eq cData26194 cData26195)

def cData26197 : TypedFormula cData13575 :=
  (.conj cData26190 cData26196)

def cData26198 : TypedTerm cData13939 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26199 : TypedTerm cData13939 cData7 :=
  (.fst cData26198)

def cData26200 : TypedTerm cData13939 cData11 :=
  (.snd cData26198)

def cData26201 : TypedTerm cData13939 cData10 :=
  (.snd cData26200)

def cData26202 : TypedTerm cData13939 cData5 :=
  (.fst cData26201)

def cData26203 : TypedTerm cData13939 cData4 :=
  (.fst cData26202)

def cData26204 : TypedTerm cData13939 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData26205 : TypedTerm cData13939 cData4 :=
  (.fst cData26204)

def cData26206 : TypedTerm cData13939 cData4 :=
  (.star cData26205)

def cData26207 : TypedTerm cData13939 cData4 :=
  (.mul cData26203 cData26206)

def cData26208 : TypedTerm cData13939 cData4 :=
  (.star cData26203)

def cData26209 : TypedTerm cData13939 cData4 :=
  (.mul cData26205 cData26208)

def cData26210 : TypedTerm cData13939 cData4 :=
  (.neg cData26209)

def cData26211 : TypedTerm cData13939 cData4 :=
  (.add cData26207 cData26210)

def cData26212 : TypedTerm cData13939 cData4 :=
  (.snd cData26202)

def cData26213 : TypedTerm cData13939 cData4 :=
  (.snd cData26204)

def cData26214 : TypedTerm cData13939 cData4 :=
  (.star cData26213)

def cData26215 : TypedTerm cData13939 cData4 :=
  (.mul cData26212 cData26214)

def cData26216 : TypedTerm cData13939 cData4 :=
  (.star cData26212)

def cData26217 : TypedTerm cData13939 cData4 :=
  (.mul cData26213 cData26216)

def cData26218 : TypedTerm cData13939 cData4 :=
  (.neg cData26217)

def cData26219 : TypedTerm cData13939 cData4 :=
  (.add cData26215 cData26218)

def cData26220 : TypedTerm cData13939 cData4 :=
  (.add cData26211 cData26219)

def cData26221 : TypedTerm cData13939 cData4 :=
  (.add cData26211 cData26220)

def cData26222 : TypedTerm cData13939 cData4 :=
  (.mul cData26221 cData13965)

def cData26223 : TypedTerm cData13939 cData4 :=
  (.mul cData26203 cData26214)

def cData26224 : TypedTerm cData13939 cData4 :=
  (.mul cData26205 cData26216)

def cData26225 : TypedTerm cData13939 cData4 :=
  (.neg cData26224)

def cData26226 : TypedTerm cData13939 cData4 :=
  (.add cData26223 cData26225)

def cData26227 : TypedTerm cData13939 cData4 :=
  (.mul cData26226 cData13971)

def cData26228 : TypedTerm cData13939 cData4 :=
  (.add cData26222 cData26227)

def cData26229 : TypedTerm cData13939 cData4 :=
  (.mul cData26212 cData26206)

def cData26230 : TypedTerm cData13939 cData4 :=
  (.mul cData26213 cData26208)

def cData26231 : TypedTerm cData13939 cData4 :=
  (.neg cData26230)

def cData26232 : TypedTerm cData13939 cData4 :=
  (.add cData26229 cData26231)

def cData26233 : TypedTerm cData13939 cData4 :=
  (.mul cData26232 cData13965)

def cData26234 : TypedTerm cData13939 cData4 :=
  (.add cData26219 cData26220)

def cData26235 : TypedTerm cData13939 cData4 :=
  (.mul cData26234 cData13971)

def cData26236 : TypedTerm cData13939 cData4 :=
  (.add cData26233 cData26235)

def cData26237 : TypedTerm cData13939 cData5 :=
  (.pair cData26228 cData26236)

def cData26238 : TypedTerm cData13939 cData6 :=
  (.app cData26199 cData26237)

def cData26239 : TypedTerm cData13939 cData4 :=
  (.mul cData26221 cData13985)

def cData26240 : TypedTerm cData13939 cData4 :=
  (.mul cData26226 cData13987)

def cData26241 : TypedTerm cData13939 cData4 :=
  (.add cData26239 cData26240)

def cData26242 : TypedTerm cData13939 cData4 :=
  (.mul cData26232 cData13985)

def cData26243 : TypedTerm cData13939 cData4 :=
  (.mul cData26234 cData13987)

def cData26244 : TypedTerm cData13939 cData4 :=
  (.add cData26242 cData26243)

def cData26245 : TypedTerm cData13939 cData5 :=
  (.pair cData26241 cData26244)

def cData26246 : TypedTerm cData13939 cData4 :=
  (.app cData26238 cData26245)

def cData26247 : TypedTerm cData13644 cData6 :=
  (.lam cData26246)

def cData26248 : TypedTerm cData13575 cData7 :=
  (.lam cData26247)

def cData26249 : TypedTerm cData13575 cData4 :=
  (.star cData13579)

def cData26250 : TypedTerm cData13575 cData4 :=
  (.mul cData26183 cData26249)

def cData26251 : TypedTerm cData13575 cData4 :=
  (.mul cData13579 cData26184)

def cData26252 : TypedTerm cData13575 cData4 :=
  (.neg cData26251)

def cData26253 : TypedTerm cData13575 cData4 :=
  (.add cData26250 cData26252)

def cData26254 : TypedTerm cData13575 cData4 :=
  (.star cData13584)

def cData26255 : TypedTerm cData13575 cData4 :=
  (.mul cData26186 cData26254)

def cData26256 : TypedTerm cData13575 cData4 :=
  (.mul cData13584 cData26187)

def cData26257 : TypedTerm cData13575 cData4 :=
  (.neg cData26256)

def cData26258 : TypedTerm cData13575 cData4 :=
  (.add cData26255 cData26257)

def cData26259 : TypedTerm cData13575 cData4 :=
  (.add cData26253 cData26258)

def cData26260 : TypedTerm cData13575 cData4 :=
  (.add cData26253 cData26259)

def cData26261 : TypedTerm cData13575 cData4 :=
  (.mul cData26260 cData26183)

def cData26262 : TypedTerm cData13575 cData4 :=
  (.mul cData26183 cData26254)

def cData26263 : TypedTerm cData13575 cData4 :=
  (.mul cData13579 cData26187)

def cData26264 : TypedTerm cData13575 cData4 :=
  (.neg cData26263)

def cData26265 : TypedTerm cData13575 cData4 :=
  (.add cData26262 cData26264)

def cData26266 : TypedTerm cData13575 cData4 :=
  (.mul cData26265 cData26186)

def cData26267 : TypedTerm cData13575 cData4 :=
  (.add cData26261 cData26266)

def cData26268 : TypedTerm cData13575 cData4 :=
  (.mul cData26186 cData26249)

def cData26269 : TypedTerm cData13575 cData4 :=
  (.mul cData13584 cData26184)

def cData26270 : TypedTerm cData13575 cData4 :=
  (.neg cData26269)

def cData26271 : TypedTerm cData13575 cData4 :=
  (.add cData26268 cData26270)

def cData26272 : TypedTerm cData13575 cData4 :=
  (.mul cData26271 cData26183)

def cData26273 : TypedTerm cData13575 cData4 :=
  (.add cData26258 cData26259)

def cData26274 : TypedTerm cData13575 cData4 :=
  (.mul cData26273 cData26186)

def cData26275 : TypedTerm cData13575 cData4 :=
  (.add cData26272 cData26274)

def cData26276 : TypedTerm cData13575 cData5 :=
  (.pair cData26267 cData26275)

def cData26277 : List Ty :=
  [cData5, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26278 : TypedTerm cData26277 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26279 : TypedTerm cData26277 cData11 :=
  (.snd cData26278)

def cData26280 : TypedTerm cData26277 cData10 :=
  (.snd cData26279)

def cData26281 : TypedTerm cData26277 cData9 :=
  (.snd cData26280)

def cData26282 : TypedTerm cData26277 cData8 :=
  (.bound (.succ .zero))

def cData26283 : TypedTerm cData26277 cData6 :=
  (.app cData26281 cData26282)

def cData26284 : TypedTerm cData26277 cData5 :=
  (.fst cData26280)

def cData26285 : TypedTerm cData26277 cData4 :=
  (.fst cData26284)

def cData26286 : TypedTerm cData26277 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData26287 : TypedTerm cData26277 cData4 :=
  (.fst cData26286)

def cData26288 : TypedTerm cData26277 cData4 :=
  (.star cData26287)

def cData26289 : TypedTerm cData26277 cData4 :=
  (.mul cData26285 cData26288)

def cData26290 : TypedTerm cData26277 cData4 :=
  (.star cData26285)

def cData26291 : TypedTerm cData26277 cData4 :=
  (.mul cData26287 cData26290)

def cData26292 : TypedTerm cData26277 cData4 :=
  (.neg cData26291)

def cData26293 : TypedTerm cData26277 cData4 :=
  (.add cData26289 cData26292)

def cData26294 : TypedTerm cData26277 cData4 :=
  (.snd cData26284)

def cData26295 : TypedTerm cData26277 cData4 :=
  (.snd cData26286)

def cData26296 : TypedTerm cData26277 cData4 :=
  (.star cData26295)

def cData26297 : TypedTerm cData26277 cData4 :=
  (.mul cData26294 cData26296)

def cData26298 : TypedTerm cData26277 cData4 :=
  (.star cData26294)

def cData26299 : TypedTerm cData26277 cData4 :=
  (.mul cData26295 cData26298)

def cData26300 : TypedTerm cData26277 cData4 :=
  (.neg cData26299)

def cData26301 : TypedTerm cData26277 cData4 :=
  (.add cData26297 cData26300)

def cData26302 : TypedTerm cData26277 cData4 :=
  (.add cData26293 cData26301)

def cData26303 : TypedTerm cData26277 cData4 :=
  (.add cData26293 cData26302)

def cData26304 : TypedTerm cData26277 cData4 :=
  (.star cData26303)

def cData26305 : TypedTerm cData26277 cData5 :=
  (.bound .zero)

def cData26306 : TypedTerm cData26277 cData4 :=
  (.fst cData26305)

def cData26307 : TypedTerm cData26277 cData4 :=
  (.mul cData26304 cData26306)

def cData26308 : TypedTerm cData26277 cData4 :=
  (.mul cData26294 cData26288)

def cData26309 : TypedTerm cData26277 cData4 :=
  (.mul cData26295 cData26290)

def cData26310 : TypedTerm cData26277 cData4 :=
  (.neg cData26309)

def cData26311 : TypedTerm cData26277 cData4 :=
  (.add cData26308 cData26310)

def cData26312 : TypedTerm cData26277 cData4 :=
  (.star cData26311)

def cData26313 : TypedTerm cData26277 cData4 :=
  (.snd cData26305)

def cData26314 : TypedTerm cData26277 cData4 :=
  (.mul cData26312 cData26313)

def cData26315 : TypedTerm cData26277 cData4 :=
  (.add cData26307 cData26314)

def cData26316 : TypedTerm cData26277 cData4 :=
  (.mul cData26285 cData26296)

def cData26317 : TypedTerm cData26277 cData4 :=
  (.mul cData26287 cData26298)

def cData26318 : TypedTerm cData26277 cData4 :=
  (.neg cData26317)

def cData26319 : TypedTerm cData26277 cData4 :=
  (.add cData26316 cData26318)

def cData26320 : TypedTerm cData26277 cData4 :=
  (.star cData26319)

def cData26321 : TypedTerm cData26277 cData4 :=
  (.mul cData26320 cData26306)

def cData26322 : TypedTerm cData26277 cData4 :=
  (.add cData26301 cData26302)

def cData26323 : TypedTerm cData26277 cData4 :=
  (.star cData26322)

def cData26324 : TypedTerm cData26277 cData4 :=
  (.mul cData26323 cData26313)

def cData26325 : TypedTerm cData26277 cData4 :=
  (.add cData26321 cData26324)

def cData26326 : TypedTerm cData26277 cData5 :=
  (.pair cData26315 cData26325)

def cData26327 : TypedTerm cData26277 cData4 :=
  (.app cData26283 cData26326)

def cData26328 : TypedTerm cData14033 cData6 :=
  (.lam cData26327)

def cData26329 : TypedTerm cData13575 cData9 :=
  (.lam cData26328)

def cData26330 : TypedTerm cData13575 cData10 :=
  (.pair cData26276 cData26329)

def cData26331 : TypedTerm cData13575 cData11 :=
  (.pair cData26195 cData26330)

def cData26332 : TypedTerm cData13575 cData12 :=
  (.pair cData26248 cData26331)

def cData26333 : TypedTerm cData13575 cData105 :=
  (.pair cData26248 cData26332)

def cData26334 : TypedTerm cData13575 cData7 :=
  (.fst cData26333)

def cData26335 : TypedTerm cData13939 cData4 :=
  (.mul cData26203 cData13948)

def cData26336 : TypedTerm cData13939 cData4 :=
  (.mul cData13947 cData26208)

def cData26337 : TypedTerm cData13939 cData4 :=
  (.neg cData26336)

def cData26338 : TypedTerm cData13939 cData4 :=
  (.add cData26335 cData26337)

def cData26339 : TypedTerm cData13939 cData4 :=
  (.mul cData26212 cData13956)

def cData26340 : TypedTerm cData13939 cData4 :=
  (.mul cData13955 cData26216)

def cData26341 : TypedTerm cData13939 cData4 :=
  (.neg cData26340)

def cData26342 : TypedTerm cData13939 cData4 :=
  (.add cData26339 cData26341)

def cData26343 : TypedTerm cData13939 cData4 :=
  (.add cData26338 cData26342)

def cData26344 : TypedTerm cData13939 cData4 :=
  (.add cData26338 cData26343)

def cData26345 : TypedTerm cData13939 cData4 :=
  (.mul cData26344 cData13965)

def cData26346 : TypedTerm cData13939 cData4 :=
  (.mul cData26203 cData13956)

def cData26347 : TypedTerm cData13939 cData4 :=
  (.mul cData13947 cData26216)

def cData26348 : TypedTerm cData13939 cData4 :=
  (.neg cData26347)

def cData26349 : TypedTerm cData13939 cData4 :=
  (.add cData26346 cData26348)

def cData26350 : TypedTerm cData13939 cData4 :=
  (.mul cData26349 cData13971)

def cData26351 : TypedTerm cData13939 cData4 :=
  (.add cData26345 cData26350)

def cData26352 : TypedTerm cData13939 cData4 :=
  (.mul cData26212 cData13948)

def cData26353 : TypedTerm cData13939 cData4 :=
  (.mul cData13955 cData26208)

def cData26354 : TypedTerm cData13939 cData4 :=
  (.neg cData26353)

def cData26355 : TypedTerm cData13939 cData4 :=
  (.add cData26352 cData26354)

def cData26356 : TypedTerm cData13939 cData4 :=
  (.mul cData26355 cData13965)

def cData26357 : TypedTerm cData13939 cData4 :=
  (.add cData26342 cData26343)

def cData26358 : TypedTerm cData13939 cData4 :=
  (.mul cData26357 cData13971)

def cData26359 : TypedTerm cData13939 cData4 :=
  (.add cData26356 cData26358)

def cData26360 : TypedTerm cData13939 cData5 :=
  (.pair cData26351 cData26359)

def cData26361 : TypedTerm cData13939 cData6 :=
  (.app cData26199 cData26360)

def cData26362 : TypedTerm cData13939 cData4 :=
  (.mul cData26344 cData13985)

def cData26363 : TypedTerm cData13939 cData4 :=
  (.mul cData26349 cData13987)

def cData26364 : TypedTerm cData13939 cData4 :=
  (.add cData26362 cData26363)

def cData26365 : TypedTerm cData13939 cData4 :=
  (.mul cData26355 cData13985)

def cData26366 : TypedTerm cData13939 cData4 :=
  (.mul cData26357 cData13987)

def cData26367 : TypedTerm cData13939 cData4 :=
  (.add cData26365 cData26366)

def cData26368 : TypedTerm cData13939 cData5 :=
  (.pair cData26364 cData26367)

def cData26369 : TypedTerm cData13939 cData4 :=
  (.app cData26361 cData26368)

def cData26370 : TypedTerm cData13644 cData6 :=
  (.lam cData26369)

def cData26371 : TypedTerm cData13575 cData7 :=
  (.lam cData26370)

def cData26372 : TypedFormula cData13575 :=
  (.eq cData26334 cData26371)

def cData26373 : TypedTerm cData13575 cData12 :=
  (.snd cData26333)

def cData26374 : TypedTerm cData13575 cData7 :=
  (.fst cData26373)

def cData26375 : TypedFormula cData13575 :=
  (.eq cData26374 cData26334)

def cData26376 : TypedTerm cData13575 cData11 :=
  (.snd cData26373)

def cData26377 : TypedTerm cData13575 cData4 :=
  (.fst cData26376)

def cData26378 : TypedFormula cData13575 :=
  (.eq cData26377 cData26195)

def cData26379 : TypedTerm cData13575 cData10 :=
  (.snd cData26376)

def cData26380 : TypedTerm cData13575 cData5 :=
  (.fst cData26379)

def cData26381 : TypedTerm cData13575 cData4 :=
  (.mul cData26183 cData13582)

def cData26382 : TypedTerm cData13575 cData4 :=
  (.mul cData13581 cData26184)

def cData26383 : TypedTerm cData13575 cData4 :=
  (.neg cData26382)

def cData26384 : TypedTerm cData13575 cData4 :=
  (.add cData26381 cData26383)

def cData26385 : TypedTerm cData13575 cData4 :=
  (.mul cData26186 cData13586)

def cData26386 : TypedTerm cData13575 cData4 :=
  (.mul cData13585 cData26187)

def cData26387 : TypedTerm cData13575 cData4 :=
  (.neg cData26386)

def cData26388 : TypedTerm cData13575 cData4 :=
  (.add cData26385 cData26387)

def cData26389 : TypedTerm cData13575 cData4 :=
  (.add cData26384 cData26388)

def cData26390 : TypedTerm cData13575 cData4 :=
  (.add cData26384 cData26389)

def cData26391 : TypedTerm cData13575 cData4 :=
  (.mul cData26390 cData26183)

def cData26392 : TypedTerm cData13575 cData4 :=
  (.mul cData26183 cData13586)

def cData26393 : TypedTerm cData13575 cData4 :=
  (.mul cData13581 cData26187)

def cData26394 : TypedTerm cData13575 cData4 :=
  (.neg cData26393)

def cData26395 : TypedTerm cData13575 cData4 :=
  (.add cData26392 cData26394)

def cData26396 : TypedTerm cData13575 cData4 :=
  (.mul cData26395 cData26186)

def cData26397 : TypedTerm cData13575 cData4 :=
  (.add cData26391 cData26396)

def cData26398 : TypedTerm cData13575 cData4 :=
  (.mul cData26186 cData13582)

def cData26399 : TypedTerm cData13575 cData4 :=
  (.mul cData13585 cData26184)

def cData26400 : TypedTerm cData13575 cData4 :=
  (.neg cData26399)

def cData26401 : TypedTerm cData13575 cData4 :=
  (.add cData26398 cData26400)

def cData26402 : TypedTerm cData13575 cData4 :=
  (.mul cData26401 cData26183)

def cData26403 : TypedTerm cData13575 cData4 :=
  (.add cData26388 cData26389)

def cData26404 : TypedTerm cData13575 cData4 :=
  (.mul cData26403 cData26186)

def cData26405 : TypedTerm cData13575 cData4 :=
  (.add cData26402 cData26404)

def cData26406 : TypedTerm cData13575 cData5 :=
  (.pair cData26397 cData26405)

def cData26407 : TypedFormula cData13575 :=
  (.eq cData26380 cData26406)

def cData26408 : TypedTerm cData14034 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26409 : TypedTerm cData14034 cData11 :=
  (.snd cData26408)

def cData26410 : TypedTerm cData14034 cData10 :=
  (.snd cData26409)

def cData26411 : TypedTerm cData14034 cData9 :=
  (.snd cData26410)

def cData26412 : TypedTerm cData14034 cData6 :=
  (.app cData26411 cData14039)

def cData26413 : TypedTerm cData14043 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData26414 : TypedTerm cData14043 cData4 :=
  (.ite cData26413 cData14061 cData14066)

def cData26415 : TypedTerm cData14043 cData4 :=
  (.mul cData14045 cData26414)

def cData26416 : TypedTerm cData14041 cData4 :=
  (.sum cData14042 cData26415)

def cData26417 : TypedTerm cData14034 cData6 :=
  (.lam cData26416)

def cData26418 : TypedFormula cData14034 :=
  (.eq cData26412 cData26417)

def cData26419 : List Ty :=
  [cData5, cData5, cData16, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26420 : TypedTerm cData26419 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData26421 : TypedTerm cData26419 cData7 :=
  (.fst cData26420)

def cData26422 : TypedTerm cData26419 cData11 :=
  (.snd cData26420)

def cData26423 : TypedTerm cData26419 cData10 :=
  (.snd cData26422)

def cData26424 : TypedTerm cData26419 cData5 :=
  (.fst cData26423)

def cData26425 : TypedTerm cData26419 cData4 :=
  (.fst cData26424)

def cData26426 : TypedTerm cData26419 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData26427 : TypedTerm cData26419 cData4 :=
  (.fst cData26426)

def cData26428 : TypedTerm cData26419 cData4 :=
  (.star cData26427)

def cData26429 : TypedTerm cData26419 cData4 :=
  (.mul cData26425 cData26428)

def cData26430 : TypedTerm cData26419 cData4 :=
  (.star cData26425)

def cData26431 : TypedTerm cData26419 cData4 :=
  (.mul cData26427 cData26430)

def cData26432 : TypedTerm cData26419 cData4 :=
  (.neg cData26431)

def cData26433 : TypedTerm cData26419 cData4 :=
  (.add cData26429 cData26432)

def cData26434 : TypedTerm cData26419 cData4 :=
  (.snd cData26424)

def cData26435 : TypedTerm cData26419 cData4 :=
  (.snd cData26426)

def cData26436 : TypedTerm cData26419 cData4 :=
  (.star cData26435)

def cData26437 : TypedTerm cData26419 cData4 :=
  (.mul cData26434 cData26436)

def cData26438 : TypedTerm cData26419 cData4 :=
  (.star cData26434)

def cData26439 : TypedTerm cData26419 cData4 :=
  (.mul cData26435 cData26438)

def cData26440 : TypedTerm cData26419 cData4 :=
  (.neg cData26439)

def cData26441 : TypedTerm cData26419 cData4 :=
  (.add cData26437 cData26440)

def cData26442 : TypedTerm cData26419 cData4 :=
  (.add cData26433 cData26441)

def cData26443 : TypedTerm cData26419 cData4 :=
  (.add cData26433 cData26442)

def cData26444 : TypedTerm cData26419 cData5 :=
  (.bound (.succ .zero))

def cData26445 : TypedTerm cData26419 cData4 :=
  (.fst cData26444)

def cData26446 : TypedTerm cData26419 cData4 :=
  (.mul cData26443 cData26445)

def cData26447 : TypedTerm cData26419 cData4 :=
  (.mul cData26425 cData26436)

def cData26448 : TypedTerm cData26419 cData4 :=
  (.mul cData26427 cData26438)

def cData26449 : TypedTerm cData26419 cData4 :=
  (.neg cData26448)

def cData26450 : TypedTerm cData26419 cData4 :=
  (.add cData26447 cData26449)

def cData26451 : TypedTerm cData26419 cData4 :=
  (.snd cData26444)

def cData26452 : TypedTerm cData26419 cData4 :=
  (.mul cData26450 cData26451)

def cData26453 : TypedTerm cData26419 cData4 :=
  (.add cData26446 cData26452)

def cData26454 : TypedTerm cData26419 cData4 :=
  (.mul cData26434 cData26428)

def cData26455 : TypedTerm cData26419 cData4 :=
  (.mul cData26435 cData26430)

def cData26456 : TypedTerm cData26419 cData4 :=
  (.neg cData26455)

def cData26457 : TypedTerm cData26419 cData4 :=
  (.add cData26454 cData26456)

def cData26458 : TypedTerm cData26419 cData4 :=
  (.mul cData26457 cData26445)

def cData26459 : TypedTerm cData26419 cData4 :=
  (.add cData26441 cData26442)

def cData26460 : TypedTerm cData26419 cData4 :=
  (.mul cData26459 cData26451)

def cData26461 : TypedTerm cData26419 cData4 :=
  (.add cData26458 cData26460)

def cData26462 : TypedTerm cData26419 cData5 :=
  (.pair cData26453 cData26461)

def cData26463 : TypedTerm cData26419 cData6 :=
  (.app cData26421 cData26462)

def cData26464 : TypedTerm cData26419 cData5 :=
  (.bound .zero)

def cData26465 : TypedTerm cData26419 cData4 :=
  (.fst cData26464)

def cData26466 : TypedTerm cData26419 cData4 :=
  (.mul cData26443 cData26465)

def cData26467 : TypedTerm cData26419 cData4 :=
  (.snd cData26464)

def cData26468 : TypedTerm cData26419 cData4 :=
  (.mul cData26450 cData26467)

def cData26469 : TypedTerm cData26419 cData4 :=
  (.add cData26466 cData26468)

def cData26470 : TypedTerm cData26419 cData4 :=
  (.mul cData26457 cData26465)

def cData26471 : TypedTerm cData26419 cData4 :=
  (.mul cData26459 cData26467)

def cData26472 : TypedTerm cData26419 cData4 :=
  (.add cData26470 cData26471)

def cData26473 : TypedTerm cData26419 cData5 :=
  (.pair cData26469 cData26472)

def cData26474 : TypedTerm cData26419 cData4 :=
  (.app cData26463 cData26473)

def cData26475 : TypedTerm cData14041 cData6 :=
  (.lam cData26474)

def cData26476 : TypedTerm cData14034 cData7 :=
  (.lam cData26475)

def cData26477 : TypedTerm cData14034 cData4 :=
  (.fst cData26409)

def cData26478 : TypedTerm cData14034 cData5 :=
  (.fst cData26410)

def cData26479 : TypedTerm cData14034 cData4 :=
  (.fst cData26478)

def cData26480 : TypedTerm cData14034 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData26481 : TypedTerm cData14034 cData4 :=
  (.fst cData26480)

def cData26482 : TypedTerm cData14034 cData4 :=
  (.star cData26481)

def cData26483 : TypedTerm cData14034 cData4 :=
  (.mul cData26479 cData26482)

def cData26484 : TypedTerm cData14034 cData4 :=
  (.star cData26479)

def cData26485 : TypedTerm cData14034 cData4 :=
  (.mul cData26481 cData26484)

def cData26486 : TypedTerm cData14034 cData4 :=
  (.neg cData26485)

def cData26487 : TypedTerm cData14034 cData4 :=
  (.add cData26483 cData26486)

def cData26488 : TypedTerm cData14034 cData4 :=
  (.snd cData26478)

def cData26489 : TypedTerm cData14034 cData4 :=
  (.snd cData26480)

def cData26490 : TypedTerm cData14034 cData4 :=
  (.star cData26489)

def cData26491 : TypedTerm cData14034 cData4 :=
  (.mul cData26488 cData26490)

def cData26492 : TypedTerm cData14034 cData4 :=
  (.star cData26488)

def cData26493 : TypedTerm cData14034 cData4 :=
  (.mul cData26489 cData26492)

def cData26494 : TypedTerm cData14034 cData4 :=
  (.neg cData26493)

def cData26495 : TypedTerm cData14034 cData4 :=
  (.add cData26491 cData26494)

def cData26496 : TypedTerm cData14034 cData4 :=
  (.add cData26487 cData26495)

def cData26497 : TypedTerm cData14034 cData4 :=
  (.add cData26487 cData26496)

def cData26498 : TypedTerm cData14034 cData4 :=
  (.mul cData26497 cData26479)

def cData26499 : TypedTerm cData14034 cData4 :=
  (.mul cData26479 cData26490)

def cData26500 : TypedTerm cData14034 cData4 :=
  (.mul cData26481 cData26492)

def cData26501 : TypedTerm cData14034 cData4 :=
  (.neg cData26500)

def cData26502 : TypedTerm cData14034 cData4 :=
  (.add cData26499 cData26501)

def cData26503 : TypedTerm cData14034 cData4 :=
  (.mul cData26502 cData26488)

def cData26504 : TypedTerm cData14034 cData4 :=
  (.add cData26498 cData26503)

def cData26505 : TypedTerm cData14034 cData4 :=
  (.mul cData26488 cData26482)

def cData26506 : TypedTerm cData14034 cData4 :=
  (.mul cData26489 cData26484)

def cData26507 : TypedTerm cData14034 cData4 :=
  (.neg cData26506)

def cData26508 : TypedTerm cData14034 cData4 :=
  (.add cData26505 cData26507)

def cData26509 : TypedTerm cData14034 cData4 :=
  (.mul cData26508 cData26479)

def cData26510 : TypedTerm cData14034 cData4 :=
  (.add cData26495 cData26496)

def cData26511 : TypedTerm cData14034 cData4 :=
  (.mul cData26510 cData26488)

def cData26512 : TypedTerm cData14034 cData4 :=
  (.add cData26509 cData26511)

def cData26513 : TypedTerm cData14034 cData5 :=
  (.pair cData26504 cData26512)

def cData26514 : List Ty :=
  [cData8, cData16, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26515 : List Ty :=
  [cData5, cData8, cData16, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26516 : TypedTerm cData26515 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData26517 : TypedTerm cData26515 cData11 :=
  (.snd cData26516)

def cData26518 : TypedTerm cData26515 cData10 :=
  (.snd cData26517)

def cData26519 : TypedTerm cData26515 cData9 :=
  (.snd cData26518)

def cData26520 : TypedTerm cData26515 cData8 :=
  (.bound (.succ .zero))

def cData26521 : TypedTerm cData26515 cData6 :=
  (.app cData26519 cData26520)

def cData26522 : TypedTerm cData26515 cData5 :=
  (.fst cData26518)

def cData26523 : TypedTerm cData26515 cData4 :=
  (.fst cData26522)

def cData26524 : TypedTerm cData26515 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData26525 : TypedTerm cData26515 cData4 :=
  (.fst cData26524)

def cData26526 : TypedTerm cData26515 cData4 :=
  (.star cData26525)

def cData26527 : TypedTerm cData26515 cData4 :=
  (.mul cData26523 cData26526)

def cData26528 : TypedTerm cData26515 cData4 :=
  (.star cData26523)

def cData26529 : TypedTerm cData26515 cData4 :=
  (.mul cData26525 cData26528)

def cData26530 : TypedTerm cData26515 cData4 :=
  (.neg cData26529)

def cData26531 : TypedTerm cData26515 cData4 :=
  (.add cData26527 cData26530)

def cData26532 : TypedTerm cData26515 cData4 :=
  (.snd cData26522)

def cData26533 : TypedTerm cData26515 cData4 :=
  (.snd cData26524)

def cData26534 : TypedTerm cData26515 cData4 :=
  (.star cData26533)

def cData26535 : TypedTerm cData26515 cData4 :=
  (.mul cData26532 cData26534)

def cData26536 : TypedTerm cData26515 cData4 :=
  (.star cData26532)

def cData26537 : TypedTerm cData26515 cData4 :=
  (.mul cData26533 cData26536)

def cData26538 : TypedTerm cData26515 cData4 :=
  (.neg cData26537)

def cData26539 : TypedTerm cData26515 cData4 :=
  (.add cData26535 cData26538)

def cData26540 : TypedTerm cData26515 cData4 :=
  (.add cData26531 cData26539)

def cData26541 : TypedTerm cData26515 cData4 :=
  (.add cData26531 cData26540)

def cData26542 : TypedTerm cData26515 cData4 :=
  (.star cData26541)

def cData26543 : TypedTerm cData26515 cData5 :=
  (.bound .zero)

def cData26544 : TypedTerm cData26515 cData4 :=
  (.fst cData26543)

def cData26545 : TypedTerm cData26515 cData4 :=
  (.mul cData26542 cData26544)

def cData26546 : TypedTerm cData26515 cData4 :=
  (.mul cData26532 cData26526)

def cData26547 : TypedTerm cData26515 cData4 :=
  (.mul cData26533 cData26528)

def cData26548 : TypedTerm cData26515 cData4 :=
  (.neg cData26547)

def cData26549 : TypedTerm cData26515 cData4 :=
  (.add cData26546 cData26548)

def cData26550 : TypedTerm cData26515 cData4 :=
  (.star cData26549)

def cData26551 : TypedTerm cData26515 cData4 :=
  (.snd cData26543)

def cData26552 : TypedTerm cData26515 cData4 :=
  (.mul cData26550 cData26551)

def cData26553 : TypedTerm cData26515 cData4 :=
  (.add cData26545 cData26552)

def cData26554 : TypedTerm cData26515 cData4 :=
  (.mul cData26523 cData26534)

def cData26555 : TypedTerm cData26515 cData4 :=
  (.mul cData26525 cData26536)

def cData26556 : TypedTerm cData26515 cData4 :=
  (.neg cData26555)

def cData26557 : TypedTerm cData26515 cData4 :=
  (.add cData26554 cData26556)

def cData26558 : TypedTerm cData26515 cData4 :=
  (.star cData26557)

def cData26559 : TypedTerm cData26515 cData4 :=
  (.mul cData26558 cData26544)

def cData26560 : TypedTerm cData26515 cData4 :=
  (.add cData26539 cData26540)

def cData26561 : TypedTerm cData26515 cData4 :=
  (.star cData26560)

def cData26562 : TypedTerm cData26515 cData4 :=
  (.mul cData26561 cData26551)

def cData26563 : TypedTerm cData26515 cData4 :=
  (.add cData26559 cData26562)

def cData26564 : TypedTerm cData26515 cData5 :=
  (.pair cData26553 cData26563)

def cData26565 : TypedTerm cData26515 cData4 :=
  (.app cData26521 cData26564)

def cData26566 : TypedTerm cData26514 cData6 :=
  (.lam cData26565)

def cData26567 : TypedTerm cData14034 cData9 :=
  (.lam cData26566)

def cData26568 : TypedTerm cData14034 cData10 :=
  (.pair cData26513 cData26567)

def cData26569 : TypedTerm cData14034 cData11 :=
  (.pair cData26477 cData26568)

def cData26570 : TypedTerm cData14034 cData12 :=
  (.pair cData26476 cData26569)

def cData26571 : TypedTerm cData14034 cData105 :=
  (.pair cData26476 cData26570)

def cData26572 : TypedTerm cData14034 cData12 :=
  (.snd cData26571)

def cData26573 : TypedTerm cData14034 cData11 :=
  (.snd cData26572)

def cData26574 : TypedTerm cData14034 cData10 :=
  (.snd cData26573)

def cData26575 : TypedTerm cData14034 cData9 :=
  (.snd cData26574)

def cData26576 : TypedTerm cData14034 cData6 :=
  (.app cData26575 cData14039)

def cData26577 : TypedTerm cData14043 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData26578 : TypedTerm cData14043 cData11 :=
  (.snd cData26577)

def cData26579 : TypedTerm cData14043 cData10 :=
  (.snd cData26578)

def cData26580 : TypedTerm cData14043 cData5 :=
  (.fst cData26579)

def cData26581 : TypedTerm cData14043 cData4 :=
  (.fst cData26580)

def cData26582 : TypedTerm cData14043 cData4 :=
  (.mul cData26581 cData14085)

def cData26583 : TypedTerm cData14043 cData4 :=
  (.star cData26581)

def cData26584 : TypedTerm cData14043 cData4 :=
  (.mul cData14084 cData26583)

def cData26585 : TypedTerm cData14043 cData4 :=
  (.neg cData26584)

def cData26586 : TypedTerm cData14043 cData4 :=
  (.add cData26582 cData26585)

def cData26587 : TypedTerm cData14043 cData4 :=
  (.snd cData26580)

def cData26588 : TypedTerm cData14043 cData4 :=
  (.mul cData26587 cData14093)

def cData26589 : TypedTerm cData14043 cData4 :=
  (.star cData26587)

def cData26590 : TypedTerm cData14043 cData4 :=
  (.mul cData14092 cData26589)

def cData26591 : TypedTerm cData14043 cData4 :=
  (.neg cData26590)

def cData26592 : TypedTerm cData14043 cData4 :=
  (.add cData26588 cData26591)

def cData26593 : TypedTerm cData14043 cData4 :=
  (.add cData26586 cData26592)

def cData26594 : TypedTerm cData14043 cData4 :=
  (.add cData26586 cData26593)

def cData26595 : TypedTerm cData14043 cData4 :=
  (.mul cData26594 cData14051)

def cData26596 : TypedTerm cData14043 cData4 :=
  (.mul cData26581 cData14093)

def cData26597 : TypedTerm cData14043 cData4 :=
  (.mul cData14084 cData26589)

def cData26598 : TypedTerm cData14043 cData4 :=
  (.neg cData26597)

def cData26599 : TypedTerm cData14043 cData4 :=
  (.add cData26596 cData26598)

def cData26600 : TypedTerm cData14043 cData4 :=
  (.mul cData26599 cData14055)

def cData26601 : TypedTerm cData14043 cData4 :=
  (.add cData26595 cData26600)

def cData26602 : TypedTerm cData14043 cData4 :=
  (.mul cData26587 cData14085)

def cData26603 : TypedTerm cData14043 cData4 :=
  (.mul cData14092 cData26583)

def cData26604 : TypedTerm cData14043 cData4 :=
  (.neg cData26603)

def cData26605 : TypedTerm cData14043 cData4 :=
  (.add cData26602 cData26604)

def cData26606 : TypedTerm cData14043 cData4 :=
  (.mul cData26605 cData14051)

def cData26607 : TypedTerm cData14043 cData4 :=
  (.add cData26592 cData26593)

def cData26608 : TypedTerm cData14043 cData4 :=
  (.mul cData26607 cData14055)

def cData26609 : TypedTerm cData14043 cData4 :=
  (.add cData26606 cData26608)

def cData26610 : TypedTerm cData14043 cData5 :=
  (.pair cData26601 cData26609)

def cData26611 : TypedTerm cData14043 cData4 :=
  (.fst cData26610)

def cData26612 : TypedTerm cData14043 cData4 :=
  (.star cData26611)

def cData26613 : TypedTerm cData14043 cData4 :=
  (.mul cData14049 cData26612)

def cData26614 : TypedTerm cData14043 cData4 :=
  (.snd cData26610)

def cData26615 : TypedTerm cData14043 cData4 :=
  (.star cData26614)

def cData26616 : TypedTerm cData14043 cData4 :=
  (.mul cData14054 cData26615)

def cData26617 : TypedTerm cData14043 cData4 :=
  (.add cData26613 cData26616)

def cData26618 : TypedTerm cData14043 cData4 :=
  (.add cData14047 cData26617)

def cData26619 : TypedTerm cData14043 cData4 :=
  (.mul cData26618 cData26618)

def cData26620 : TypedTerm cData14043 cData4 :=
  (.mul cData26619 cData26618)

def cData26621 : TypedTerm cData14043 cData4 :=
  (.neg cData26617)

def cData26622 : TypedTerm cData14043 cData4 :=
  (.add cData14047 cData26621)

def cData26623 : TypedTerm cData14043 cData4 :=
  (.mul cData26622 cData26622)

def cData26624 : TypedTerm cData14043 cData4 :=
  (.mul cData26623 cData26622)

def cData26625 : TypedTerm cData14043 cData4 :=
  (.inv cData26624)

def cData26626 : TypedTerm cData14043 cData4 :=
  (.ite cData26413 cData26620 cData26625)

def cData26627 : TypedTerm cData14043 cData4 :=
  (.mul cData14045 cData26626)

def cData26628 : TypedTerm cData14041 cData4 :=
  (.sum cData14042 cData26627)

def cData26629 : TypedTerm cData14034 cData6 :=
  (.lam cData26628)

def cData26630 : TypedFormula cData14034 :=
  (.eq cData26576 cData26629)

def cData26631 : TypedFormula cData14034 :=
  (.imp cData26418 cData26630)

def cData26632 : TypedFormula cData14033 :=
  (.all cData16 cData26631)

def cData26633 : TypedFormula cData13575 :=
  (.all cData8 cData26632)

def cData26634 : TypedFormula cData13575 :=
  (.conj cData26407 cData26633)

def cData26635 : TypedFormula cData13575 :=
  (.conj cData26378 cData26634)

def cData26636 : TypedFormula cData13575 :=
  (.conj cData26375 cData26635)

def cData26637 : TypedFormula cData13575 :=
  (.conj cData26372 cData26636)

def cData26638 : TypedFormula cData13575 :=
  (.conj cData26197 cData26637)

def cData26639 : TypedFormula cData12786 :=
  (.ex cData5 cData26638)

def cData26640 : TypedFormula cData12786 :=
  (.conj cData26007 cData26639)

def cData26641 : TypedFormula cData12786 :=
  (.conj cData26178 cData26640)

def cData26642 : TypedFormula cData12786 :=
  (.imp cData26017 cData26641)

def cData26643 : TypedFormula cData12786 :=
  (.imp cData26007 cData26642)

def cData26644 : TypedFormula cData12786 :=
  (.imp cData25983 cData26643)

def cData26645 : TypedFormula cData12785 :=
  (.all cData5 cData26644)

def cData26646 : TypedFormula cData12784 :=
  (.all cData12 cData26645)

def cData26647 : TypedFormula cData1330 :=
  (.all cData2 cData26646)

def cData26648 : List (TypedFormula cData12786) :=
  [cData25983, cData14147, cData14164, cData14167]

def cData26649 : List (TypedFormula cData12786) :=
  [cData26007, cData25983, cData14147, cData14164, cData14167]

def cData26650 : List (TypedFormula cData12786) :=
  [cData26017, cData26007, cData25983, cData14147, cData14164, cData14167]

def cData26651 : TypedTerm cData13740 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData26652 : TypedTerm cData13740 cData11 :=
  (.snd cData26651)

def cData26653 : TypedTerm cData13740 cData10 :=
  (.snd cData26652)

def cData26654 : TypedTerm cData13740 cData5 :=
  (.fst cData26653)

def cData26655 : TypedTerm cData13740 cData4 :=
  (.fst cData26654)

def cData26656 : TypedTerm cData13740 cData4 :=
  (.star cData26655)

def cData26657 : TypedTerm cData13740 cData5 :=
  (.bound (.succ .zero))

def cData26658 : TypedTerm cData13740 cData4 :=
  (.fst cData26657)

def cData26659 : TypedTerm cData13740 cData4 :=
  (.mul cData26656 cData26658)

def cData26660 : TypedTerm cData13740 cData4 :=
  (.snd cData26654)

def cData26661 : TypedTerm cData13740 cData4 :=
  (.star cData26660)

def cData26662 : TypedTerm cData13740 cData4 :=
  (.snd cData26657)

def cData26663 : TypedTerm cData13740 cData4 :=
  (.mul cData26661 cData26662)

def cData26664 : TypedTerm cData13740 cData4 :=
  (.add cData26659 cData26663)

def cData26665 : TypedTerm cData13740 cData4 :=
  .zero

def cData26666 : TypedFormula cData13740 :=
  (.eq cData26664 cData26665)

def cData26667 : TypedTerm cData13740 cData4 :=
  (.mul cData26655 cData26662)

def cData26668 : TypedTerm cData13740 cData4 :=
  (.mul cData26660 cData26658)

def cData26669 : TypedTerm cData13740 cData4 :=
  (.neg cData26668)

def cData26670 : TypedTerm cData13740 cData4 :=
  (.add cData26667 cData26669)

def cData26671 : TypedTerm cData13740 cData4 :=
  (.fst cData26652)

def cData26672 : TypedFormula cData13740 :=
  (.eq cData26670 cData26671)

def cData26673 : TypedFormula cData13740 :=
  (.conj cData26666 cData26672)

def cData26674 : TypedTerm cData13740 cData7 :=
  (.fst cData26651)

def cData26675 : List Ty :=
  [cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26676 : List Ty :=
  [cData5, cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26677 : TypedTerm cData26676 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData26678 : TypedTerm cData26676 cData4 :=
  .one

def cData26679 : TypedTerm cData26676 cData5 :=
  (.bound (.succ .zero))

def cData26680 : TypedTerm cData26676 cData4 :=
  (.fst cData26679)

def cData26681 : TypedTerm cData26676 cData5 :=
  (.bound .zero)

def cData26682 : TypedTerm cData26676 cData4 :=
  (.fst cData26681)

def cData26683 : TypedTerm cData26676 cData4 :=
  (.star cData26682)

def cData26684 : TypedTerm cData26676 cData4 :=
  (.mul cData26680 cData26683)

def cData26685 : TypedTerm cData26676 cData4 :=
  (.snd cData26679)

def cData26686 : TypedTerm cData26676 cData4 :=
  (.snd cData26681)

def cData26687 : TypedTerm cData26676 cData4 :=
  (.star cData26686)

def cData26688 : TypedTerm cData26676 cData4 :=
  (.mul cData26685 cData26687)

def cData26689 : TypedTerm cData26676 cData4 :=
  (.add cData26684 cData26688)

def cData26690 : TypedTerm cData26676 cData4 :=
  (.add cData26678 cData26689)

def cData26691 : TypedTerm cData26676 cData4 :=
  (.mul cData26690 cData26690)

def cData26692 : TypedTerm cData26676 cData4 :=
  (.mul cData26691 cData26690)

def cData26693 : TypedTerm cData26676 cData4 :=
  (.neg cData26689)

def cData26694 : TypedTerm cData26676 cData4 :=
  (.add cData26678 cData26693)

def cData26695 : TypedTerm cData26676 cData4 :=
  (.mul cData26694 cData26694)

def cData26696 : TypedTerm cData26676 cData4 :=
  (.mul cData26695 cData26694)

def cData26697 : TypedTerm cData26676 cData4 :=
  (.inv cData26696)

def cData26698 : TypedTerm cData26676 cData4 :=
  (.ite cData26677 cData26692 cData26697)

def cData26699 : TypedTerm cData26675 cData6 :=
  (.lam cData26698)

def cData26700 : TypedTerm cData13740 cData7 :=
  (.lam cData26699)

def cData26701 : TypedFormula cData13740 :=
  (.eq cData26674 cData26700)

def cData26702 : TypedTerm cData13740 cData4 :=
  (.star cData26671)

def cData26703 : TypedTerm cData13740 cData4 :=
  (.mul cData26702 cData26671)

def cData26704 : TypedTerm cData13740 cData4 :=
  .one

def cData26705 : TypedFormula cData13740 :=
  (.eq cData26703 cData26704)

def cData26706 : TypedTerm cData13740 cData4 :=
  (.mul cData26656 cData26655)

def cData26707 : TypedTerm cData13740 cData4 :=
  (.mul cData26661 cData26660)

def cData26708 : TypedTerm cData13740 cData4 :=
  (.add cData26706 cData26707)

def cData26709 : TypedFormula cData13740 :=
  (.eq cData26708 cData26704)

def cData26710 : TypedFormula cData13740 :=
  (.conj cData26705 cData26709)

def cData26711 : TypedFormula cData13740 :=
  (.conj cData26701 cData26710)

def cData26712 : List Ty :=
  [cData8, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26713 : List Ty :=
  [cData16, cData8, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26714 : TypedTerm cData26713 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26715 : TypedTerm cData26713 cData11 :=
  (.snd cData26714)

def cData26716 : TypedTerm cData26713 cData10 :=
  (.snd cData26715)

def cData26717 : TypedTerm cData26713 cData9 :=
  (.snd cData26716)

def cData26718 : TypedTerm cData26713 cData8 :=
  (.bound (.succ .zero))

def cData26719 : TypedTerm cData26713 cData6 :=
  (.app cData26717 cData26718)

def cData26720 : List Ty :=
  [cData5, cData16, cData8, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26721 : TypedTerm cData26720 cData16 :=
  (.bound (.succ .zero))

def cData26722 : List Ty :=
  [cData15, cData5, cData16, cData8, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26723 : TypedTerm cData26722 cData15 :=
  (.bound .zero)

def cData26724 : TypedTerm cData26722 cData4 :=
  (.fst cData26723)

def cData26725 : TypedTerm cData26722 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData26726 : TypedTerm cData26722 cData4 :=
  .one

def cData26727 : TypedTerm cData26722 cData5 :=
  (.bound (.succ .zero))

def cData26728 : TypedTerm cData26722 cData4 :=
  (.fst cData26727)

def cData26729 : TypedTerm cData26722 cData5 :=
  (.snd cData26723)

def cData26730 : TypedTerm cData26722 cData4 :=
  (.fst cData26729)

def cData26731 : TypedTerm cData26722 cData4 :=
  (.star cData26730)

def cData26732 : TypedTerm cData26722 cData4 :=
  (.mul cData26728 cData26731)

def cData26733 : TypedTerm cData26722 cData4 :=
  (.snd cData26727)

def cData26734 : TypedTerm cData26722 cData4 :=
  (.snd cData26729)

def cData26735 : TypedTerm cData26722 cData4 :=
  (.star cData26734)

def cData26736 : TypedTerm cData26722 cData4 :=
  (.mul cData26733 cData26735)

def cData26737 : TypedTerm cData26722 cData4 :=
  (.add cData26732 cData26736)

def cData26738 : TypedTerm cData26722 cData4 :=
  (.add cData26726 cData26737)

def cData26739 : TypedTerm cData26722 cData4 :=
  (.mul cData26738 cData26738)

def cData26740 : TypedTerm cData26722 cData4 :=
  (.mul cData26739 cData26738)

def cData26741 : TypedTerm cData26722 cData4 :=
  (.neg cData26737)

def cData26742 : TypedTerm cData26722 cData4 :=
  (.add cData26726 cData26741)

def cData26743 : TypedTerm cData26722 cData4 :=
  (.mul cData26742 cData26742)

def cData26744 : TypedTerm cData26722 cData4 :=
  (.mul cData26743 cData26742)

def cData26745 : TypedTerm cData26722 cData4 :=
  (.inv cData26744)

def cData26746 : TypedTerm cData26722 cData4 :=
  (.ite cData26725 cData26740 cData26745)

def cData26747 : TypedTerm cData26722 cData4 :=
  (.mul cData26724 cData26746)

def cData26748 : TypedTerm cData26720 cData4 :=
  (.sum cData26721 cData26747)

def cData26749 : TypedTerm cData26713 cData6 :=
  (.lam cData26748)

def cData26750 : TypedFormula cData26713 :=
  (.eq cData26719 cData26749)

def cData26751 : TypedFormula cData26712 :=
  (.ex cData16 cData26750)

def cData26752 : TypedFormula cData13740 :=
  (.all cData8 cData26751)

def cData26753 : TypedTerm cData26713 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData26754 : TypedTerm cData26713 cData12 :=
  (.snd cData26753)

def cData26755 : TypedTerm cData26713 cData11 :=
  (.snd cData26754)

def cData26756 : TypedTerm cData26713 cData10 :=
  (.snd cData26755)

def cData26757 : TypedTerm cData26713 cData9 :=
  (.snd cData26756)

def cData26758 : TypedTerm cData26713 cData6 :=
  (.app cData26757 cData26718)

def cData26759 : TypedTerm cData26722 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData26760 : TypedTerm cData26722 cData4 :=
  (.ite cData26759 cData26740 cData26745)

def cData26761 : TypedTerm cData26722 cData4 :=
  (.mul cData26724 cData26760)

def cData26762 : TypedTerm cData26720 cData4 :=
  (.sum cData26721 cData26761)

def cData26763 : TypedTerm cData26713 cData6 :=
  (.lam cData26762)

def cData26764 : TypedFormula cData26713 :=
  (.eq cData26758 cData26763)

def cData26765 : TypedFormula cData26712 :=
  (.ex cData16 cData26764)

def cData26766 : TypedFormula cData13740 :=
  (.all cData8 cData26765)

def cData26767 : TypedTerm cData13740 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData26768 : TypedTerm cData13740 cData7 :=
  (.fst cData26767)

def cData26769 : TypedTerm cData26676 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData26770 : TypedTerm cData26676 cData4 :=
  (.ite cData26769 cData26692 cData26697)

def cData26771 : TypedTerm cData26675 cData6 :=
  (.lam cData26770)

def cData26772 : TypedTerm cData13740 cData7 :=
  (.lam cData26771)

def cData26773 : TypedFormula cData13740 :=
  (.eq cData26768 cData26772)

def cData26774 : TypedTerm cData13740 cData11 :=
  (.snd cData26767)

def cData26775 : TypedTerm cData13740 cData4 :=
  (.fst cData26774)

def cData26776 : TypedTerm cData13740 cData4 :=
  (.star cData26775)

def cData26777 : TypedTerm cData13740 cData4 :=
  (.mul cData26776 cData26775)

def cData26778 : TypedFormula cData13740 :=
  (.eq cData26777 cData26704)

def cData26779 : TypedTerm cData13740 cData10 :=
  (.snd cData26774)

def cData26780 : TypedTerm cData13740 cData5 :=
  (.fst cData26779)

def cData26781 : TypedTerm cData13740 cData4 :=
  (.fst cData26780)

def cData26782 : TypedTerm cData13740 cData4 :=
  (.star cData26781)

def cData26783 : TypedTerm cData13740 cData4 :=
  (.mul cData26782 cData26781)

def cData26784 : TypedTerm cData13740 cData4 :=
  (.snd cData26780)

def cData26785 : TypedTerm cData13740 cData4 :=
  (.star cData26784)

def cData26786 : TypedTerm cData13740 cData4 :=
  (.mul cData26785 cData26784)

def cData26787 : TypedTerm cData13740 cData4 :=
  (.add cData26783 cData26786)

def cData26788 : TypedFormula cData13740 :=
  (.eq cData26787 cData26704)

def cData26789 : TypedFormula cData13740 :=
  (.conj cData26778 cData26788)

def cData26790 : TypedFormula cData13740 :=
  (.conj cData26773 cData26789)

def cData26791 : TypedTerm cData26675 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData26792 : TypedTerm cData26675 cData11 :=
  (.snd cData26791)

def cData26793 : TypedTerm cData26675 cData10 :=
  (.snd cData26792)

def cData26794 : TypedTerm cData26675 cData5 :=
  (.fst cData26793)

def cData26795 : TypedTerm cData26675 cData4 :=
  (.fst cData26794)

def cData26796 : TypedTerm cData26675 cData4 :=
  (.star cData26795)

def cData26797 : TypedTerm cData26675 cData5 :=
  (.bound .zero)

def cData26798 : TypedTerm cData26675 cData4 :=
  (.fst cData26797)

def cData26799 : TypedTerm cData26675 cData4 :=
  (.mul cData26796 cData26798)

def cData26800 : TypedTerm cData26675 cData4 :=
  (.snd cData26794)

def cData26801 : TypedTerm cData26675 cData4 :=
  (.star cData26800)

def cData26802 : TypedTerm cData26675 cData4 :=
  (.snd cData26797)

def cData26803 : TypedTerm cData26675 cData4 :=
  (.mul cData26801 cData26802)

def cData26804 : TypedTerm cData26675 cData4 :=
  (.add cData26799 cData26803)

def cData26805 : TypedTerm cData26675 cData4 :=
  .zero

def cData26806 : TypedFormula cData26675 :=
  (.eq cData26804 cData26805)

def cData26807 : TypedTerm cData26675 cData4 :=
  (.mul cData26795 cData26802)

def cData26808 : TypedTerm cData26675 cData4 :=
  (.mul cData26800 cData26798)

def cData26809 : TypedTerm cData26675 cData4 :=
  (.neg cData26808)

def cData26810 : TypedTerm cData26675 cData4 :=
  (.add cData26807 cData26809)

def cData26811 : TypedTerm cData26675 cData4 :=
  (.fst cData26792)

def cData26812 : TypedFormula cData26675 :=
  (.eq cData26810 cData26811)

def cData26813 : TypedFormula cData26675 :=
  (.conj cData26806 cData26812)

def cData26814 : TypedTerm cData26675 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData26815 : TypedTerm cData26675 cData7 :=
  (.fst cData26814)

def cData26816 : List Ty :=
  [cData5, cData5, cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26817 : TypedTerm cData26816 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData26818 : TypedTerm cData26816 cData7 :=
  (.fst cData26817)

def cData26819 : TypedTerm cData26816 cData11 :=
  (.snd cData26817)

def cData26820 : TypedTerm cData26816 cData10 :=
  (.snd cData26819)

def cData26821 : TypedTerm cData26816 cData5 :=
  (.fst cData26820)

def cData26822 : TypedTerm cData26816 cData4 :=
  (.fst cData26821)

def cData26823 : TypedTerm cData26816 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData26824 : TypedTerm cData26816 cData4 :=
  (.fst cData26823)

def cData26825 : TypedTerm cData26816 cData4 :=
  (.star cData26824)

def cData26826 : TypedTerm cData26816 cData4 :=
  (.mul cData26822 cData26825)

def cData26827 : TypedTerm cData26816 cData4 :=
  (.star cData26822)

def cData26828 : TypedTerm cData26816 cData4 :=
  (.mul cData26824 cData26827)

def cData26829 : TypedTerm cData26816 cData4 :=
  (.neg cData26828)

def cData26830 : TypedTerm cData26816 cData4 :=
  (.add cData26826 cData26829)

def cData26831 : TypedTerm cData26816 cData4 :=
  (.snd cData26821)

def cData26832 : TypedTerm cData26816 cData4 :=
  (.snd cData26823)

def cData26833 : TypedTerm cData26816 cData4 :=
  (.star cData26832)

def cData26834 : TypedTerm cData26816 cData4 :=
  (.mul cData26831 cData26833)

def cData26835 : TypedTerm cData26816 cData4 :=
  (.star cData26831)

def cData26836 : TypedTerm cData26816 cData4 :=
  (.mul cData26832 cData26835)

def cData26837 : TypedTerm cData26816 cData4 :=
  (.neg cData26836)

def cData26838 : TypedTerm cData26816 cData4 :=
  (.add cData26834 cData26837)

def cData26839 : TypedTerm cData26816 cData4 :=
  (.add cData26830 cData26838)

def cData26840 : TypedTerm cData26816 cData4 :=
  (.add cData26830 cData26839)

def cData26841 : TypedTerm cData26816 cData5 :=
  (.bound (.succ .zero))

def cData26842 : TypedTerm cData26816 cData4 :=
  (.fst cData26841)

def cData26843 : TypedTerm cData26816 cData4 :=
  (.mul cData26840 cData26842)

def cData26844 : TypedTerm cData26816 cData4 :=
  (.mul cData26822 cData26833)

def cData26845 : TypedTerm cData26816 cData4 :=
  (.mul cData26824 cData26835)

def cData26846 : TypedTerm cData26816 cData4 :=
  (.neg cData26845)

def cData26847 : TypedTerm cData26816 cData4 :=
  (.add cData26844 cData26846)

def cData26848 : TypedTerm cData26816 cData4 :=
  (.snd cData26841)

def cData26849 : TypedTerm cData26816 cData4 :=
  (.mul cData26847 cData26848)

def cData26850 : TypedTerm cData26816 cData4 :=
  (.add cData26843 cData26849)

def cData26851 : TypedTerm cData26816 cData4 :=
  (.mul cData26831 cData26825)

def cData26852 : TypedTerm cData26816 cData4 :=
  (.mul cData26832 cData26827)

def cData26853 : TypedTerm cData26816 cData4 :=
  (.neg cData26852)

def cData26854 : TypedTerm cData26816 cData4 :=
  (.add cData26851 cData26853)

def cData26855 : TypedTerm cData26816 cData4 :=
  (.mul cData26854 cData26842)

def cData26856 : TypedTerm cData26816 cData4 :=
  (.add cData26838 cData26839)

def cData26857 : TypedTerm cData26816 cData4 :=
  (.mul cData26856 cData26848)

def cData26858 : TypedTerm cData26816 cData4 :=
  (.add cData26855 cData26857)

def cData26859 : TypedTerm cData26816 cData5 :=
  (.pair cData26850 cData26858)

def cData26860 : TypedTerm cData26816 cData6 :=
  (.app cData26818 cData26859)

def cData26861 : TypedTerm cData26816 cData5 :=
  (.bound .zero)

def cData26862 : TypedTerm cData26816 cData4 :=
  (.fst cData26861)

def cData26863 : TypedTerm cData26816 cData4 :=
  (.mul cData26840 cData26862)

def cData26864 : TypedTerm cData26816 cData4 :=
  (.snd cData26861)

def cData26865 : TypedTerm cData26816 cData4 :=
  (.mul cData26847 cData26864)

def cData26866 : TypedTerm cData26816 cData4 :=
  (.add cData26863 cData26865)

def cData26867 : TypedTerm cData26816 cData4 :=
  (.mul cData26854 cData26862)

def cData26868 : TypedTerm cData26816 cData4 :=
  (.mul cData26856 cData26864)

def cData26869 : TypedTerm cData26816 cData4 :=
  (.add cData26867 cData26868)

def cData26870 : TypedTerm cData26816 cData5 :=
  (.pair cData26866 cData26869)

def cData26871 : TypedTerm cData26816 cData4 :=
  (.app cData26860 cData26870)

def cData26872 : TypedTerm cData26676 cData6 :=
  (.lam cData26871)

def cData26873 : TypedTerm cData26675 cData7 :=
  (.lam cData26872)

def cData26874 : TypedFormula cData26675 :=
  (.eq cData26815 cData26873)

def cData26875 : TypedTerm cData26675 cData12 :=
  (.snd cData26814)

def cData26876 : TypedTerm cData26675 cData7 :=
  (.fst cData26875)

def cData26877 : TypedFormula cData26675 :=
  (.eq cData26876 cData26815)

def cData26878 : TypedTerm cData26675 cData11 :=
  (.snd cData26875)

def cData26879 : TypedTerm cData26675 cData4 :=
  (.fst cData26878)

def cData26880 : TypedFormula cData26675 :=
  (.eq cData26879 cData26811)

def cData26881 : TypedTerm cData26675 cData10 :=
  (.snd cData26878)

def cData26882 : TypedTerm cData26675 cData5 :=
  (.fst cData26881)

def cData26883 : TypedTerm cData26675 cData4 :=
  (.star cData26798)

def cData26884 : TypedTerm cData26675 cData4 :=
  (.mul cData26795 cData26883)

def cData26885 : TypedTerm cData26675 cData4 :=
  (.mul cData26798 cData26796)

def cData26886 : TypedTerm cData26675 cData4 :=
  (.neg cData26885)

def cData26887 : TypedTerm cData26675 cData4 :=
  (.add cData26884 cData26886)

def cData26888 : TypedTerm cData26675 cData4 :=
  (.star cData26802)

def cData26889 : TypedTerm cData26675 cData4 :=
  (.mul cData26800 cData26888)

def cData26890 : TypedTerm cData26675 cData4 :=
  (.mul cData26802 cData26801)

def cData26891 : TypedTerm cData26675 cData4 :=
  (.neg cData26890)

def cData26892 : TypedTerm cData26675 cData4 :=
  (.add cData26889 cData26891)

def cData26893 : TypedTerm cData26675 cData4 :=
  (.add cData26887 cData26892)

def cData26894 : TypedTerm cData26675 cData4 :=
  (.add cData26887 cData26893)

def cData26895 : TypedTerm cData26675 cData4 :=
  (.mul cData26894 cData26795)

def cData26896 : TypedTerm cData26675 cData4 :=
  (.mul cData26795 cData26888)

def cData26897 : TypedTerm cData26675 cData4 :=
  (.mul cData26798 cData26801)

def cData26898 : TypedTerm cData26675 cData4 :=
  (.neg cData26897)

def cData26899 : TypedTerm cData26675 cData4 :=
  (.add cData26896 cData26898)

def cData26900 : TypedTerm cData26675 cData4 :=
  (.mul cData26899 cData26800)

def cData26901 : TypedTerm cData26675 cData4 :=
  (.add cData26895 cData26900)

def cData26902 : TypedTerm cData26675 cData4 :=
  (.mul cData26800 cData26883)

def cData26903 : TypedTerm cData26675 cData4 :=
  (.mul cData26802 cData26796)

def cData26904 : TypedTerm cData26675 cData4 :=
  (.neg cData26903)

def cData26905 : TypedTerm cData26675 cData4 :=
  (.add cData26902 cData26904)

def cData26906 : TypedTerm cData26675 cData4 :=
  (.mul cData26905 cData26795)

def cData26907 : TypedTerm cData26675 cData4 :=
  (.add cData26892 cData26893)

def cData26908 : TypedTerm cData26675 cData4 :=
  (.mul cData26907 cData26800)

def cData26909 : TypedTerm cData26675 cData4 :=
  (.add cData26906 cData26908)

def cData26910 : TypedTerm cData26675 cData5 :=
  (.pair cData26901 cData26909)

def cData26911 : TypedFormula cData26675 :=
  (.eq cData26882 cData26910)

def cData26912 : List Ty :=
  [cData8, cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26913 : List Ty :=
  [cData16, cData8, cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26914 : TypedTerm cData26913 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData26915 : TypedTerm cData26913 cData11 :=
  (.snd cData26914)

def cData26916 : TypedTerm cData26913 cData10 :=
  (.snd cData26915)

def cData26917 : TypedTerm cData26913 cData9 :=
  (.snd cData26916)

def cData26918 : TypedTerm cData26913 cData8 :=
  (.bound (.succ .zero))

def cData26919 : TypedTerm cData26913 cData6 :=
  (.app cData26917 cData26918)

def cData26920 : List Ty :=
  [cData5, cData16, cData8, cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26921 : TypedTerm cData26920 cData16 :=
  (.bound (.succ .zero))

def cData26922 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData26923 : TypedTerm cData26922 cData15 :=
  (.bound .zero)

def cData26924 : TypedTerm cData26922 cData4 :=
  (.fst cData26923)

def cData26925 : TypedTerm cData26922 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData26926 : TypedTerm cData26922 cData4 :=
  .one

def cData26927 : TypedTerm cData26922 cData5 :=
  (.bound (.succ .zero))

def cData26928 : TypedTerm cData26922 cData4 :=
  (.fst cData26927)

def cData26929 : TypedTerm cData26922 cData5 :=
  (.snd cData26923)

def cData26930 : TypedTerm cData26922 cData4 :=
  (.fst cData26929)

def cData26931 : TypedTerm cData26922 cData4 :=
  (.star cData26930)

def cData26932 : TypedTerm cData26922 cData4 :=
  (.mul cData26928 cData26931)

def cData26933 : TypedTerm cData26922 cData4 :=
  (.snd cData26927)

def cData26934 : TypedTerm cData26922 cData4 :=
  (.snd cData26929)

def cData26935 : TypedTerm cData26922 cData4 :=
  (.star cData26934)

def cData26936 : TypedTerm cData26922 cData4 :=
  (.mul cData26933 cData26935)

def cData26937 : TypedTerm cData26922 cData4 :=
  (.add cData26932 cData26936)

def cData26938 : TypedTerm cData26922 cData4 :=
  (.add cData26926 cData26937)

def cData26939 : TypedTerm cData26922 cData4 :=
  (.mul cData26938 cData26938)

def cData26940 : TypedTerm cData26922 cData4 :=
  (.mul cData26939 cData26938)

def cData26941 : TypedTerm cData26922 cData4 :=
  (.neg cData26937)

def cData26942 : TypedTerm cData26922 cData4 :=
  (.add cData26926 cData26941)

def cData26943 : TypedTerm cData26922 cData4 :=
  (.mul cData26942 cData26942)

def cData26944 : TypedTerm cData26922 cData4 :=
  (.mul cData26943 cData26942)

def cData26945 : TypedTerm cData26922 cData4 :=
  (.inv cData26944)

def cData26946 : TypedTerm cData26922 cData4 :=
  (.ite cData26925 cData26940 cData26945)

def cData26947 : TypedTerm cData26922 cData4 :=
  (.mul cData26924 cData26946)

def cData26948 : TypedTerm cData26920 cData4 :=
  (.sum cData26921 cData26947)

def cData26949 : TypedTerm cData26913 cData6 :=
  (.lam cData26948)

def cData26950 : TypedFormula cData26913 :=
  (.eq cData26919 cData26949)

def cData26951 : TypedTerm cData26913 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData26952 : TypedTerm cData26913 cData12 :=
  (.snd cData26951)

def cData26953 : TypedTerm cData26913 cData11 :=
  (.snd cData26952)

def cData26954 : TypedTerm cData26913 cData10 :=
  (.snd cData26953)

def cData26955 : TypedTerm cData26913 cData9 :=
  (.snd cData26954)

def cData26956 : TypedTerm cData26913 cData6 :=
  (.app cData26955 cData26918)

def cData26957 : TypedTerm cData26922 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData26958 : TypedTerm cData26922 cData11 :=
  (.snd cData26957)

def cData26959 : TypedTerm cData26922 cData10 :=
  (.snd cData26958)

def cData26960 : TypedTerm cData26922 cData5 :=
  (.fst cData26959)

def cData26961 : TypedTerm cData26922 cData4 :=
  (.fst cData26960)

def cData26962 : TypedTerm cData26922 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData26963 : TypedTerm cData26922 cData4 :=
  (.fst cData26962)

def cData26964 : TypedTerm cData26922 cData4 :=
  (.star cData26963)

def cData26965 : TypedTerm cData26922 cData4 :=
  (.mul cData26961 cData26964)

def cData26966 : TypedTerm cData26922 cData4 :=
  (.star cData26961)

def cData26967 : TypedTerm cData26922 cData4 :=
  (.mul cData26963 cData26966)

def cData26968 : TypedTerm cData26922 cData4 :=
  (.neg cData26967)

def cData26969 : TypedTerm cData26922 cData4 :=
  (.add cData26965 cData26968)

def cData26970 : TypedTerm cData26922 cData4 :=
  (.snd cData26960)

def cData26971 : TypedTerm cData26922 cData4 :=
  (.snd cData26962)

def cData26972 : TypedTerm cData26922 cData4 :=
  (.star cData26971)

def cData26973 : TypedTerm cData26922 cData4 :=
  (.mul cData26970 cData26972)

def cData26974 : TypedTerm cData26922 cData4 :=
  (.star cData26970)

def cData26975 : TypedTerm cData26922 cData4 :=
  (.mul cData26971 cData26974)

def cData26976 : TypedTerm cData26922 cData4 :=
  (.neg cData26975)

def cData26977 : TypedTerm cData26922 cData4 :=
  (.add cData26973 cData26976)

def cData26978 : TypedTerm cData26922 cData4 :=
  (.add cData26969 cData26977)

def cData26979 : TypedTerm cData26922 cData4 :=
  (.add cData26969 cData26978)

def cData26980 : TypedTerm cData26922 cData4 :=
  (.mul cData26979 cData26930)

def cData26981 : TypedTerm cData26922 cData4 :=
  (.mul cData26961 cData26972)

def cData26982 : TypedTerm cData26922 cData4 :=
  (.mul cData26963 cData26974)

def cData26983 : TypedTerm cData26922 cData4 :=
  (.neg cData26982)

def cData26984 : TypedTerm cData26922 cData4 :=
  (.add cData26981 cData26983)

def cData26985 : TypedTerm cData26922 cData4 :=
  (.mul cData26984 cData26934)

def cData26986 : TypedTerm cData26922 cData4 :=
  (.add cData26980 cData26985)

def cData26987 : TypedTerm cData26922 cData4 :=
  (.mul cData26970 cData26964)

def cData26988 : TypedTerm cData26922 cData4 :=
  (.mul cData26971 cData26966)

def cData26989 : TypedTerm cData26922 cData4 :=
  (.neg cData26988)

def cData26990 : TypedTerm cData26922 cData4 :=
  (.add cData26987 cData26989)

def cData26991 : TypedTerm cData26922 cData4 :=
  (.mul cData26990 cData26930)

def cData26992 : TypedTerm cData26922 cData4 :=
  (.add cData26977 cData26978)

def cData26993 : TypedTerm cData26922 cData4 :=
  (.mul cData26992 cData26934)

def cData26994 : TypedTerm cData26922 cData4 :=
  (.add cData26991 cData26993)

def cData26995 : TypedTerm cData26922 cData5 :=
  (.pair cData26986 cData26994)

def cData26996 : TypedTerm cData26922 cData4 :=
  (.fst cData26995)

def cData26997 : TypedTerm cData26922 cData4 :=
  (.star cData26996)

def cData26998 : TypedTerm cData26922 cData4 :=
  (.mul cData26928 cData26997)

def cData26999 : TypedTerm cData26922 cData4 :=
  (.snd cData26995)

def cData27000 : TypedTerm cData26922 cData4 :=
  (.star cData26999)

def cData27001 : TypedTerm cData26922 cData4 :=
  (.mul cData26933 cData27000)

def cData27002 : TypedTerm cData26922 cData4 :=
  (.add cData26998 cData27001)

def cData27003 : TypedTerm cData26922 cData4 :=
  (.add cData26926 cData27002)

def cData27004 : TypedTerm cData26922 cData4 :=
  (.mul cData27003 cData27003)

def cData27005 : TypedTerm cData26922 cData4 :=
  (.mul cData27004 cData27003)

def cData27006 : TypedTerm cData26922 cData4 :=
  (.neg cData27002)

def cData27007 : TypedTerm cData26922 cData4 :=
  (.add cData26926 cData27006)

def cData27008 : TypedTerm cData26922 cData4 :=
  (.mul cData27007 cData27007)

def cData27009 : TypedTerm cData26922 cData4 :=
  (.mul cData27008 cData27007)

def cData27010 : TypedTerm cData26922 cData4 :=
  (.inv cData27009)

def cData27011 : TypedTerm cData26922 cData4 :=
  (.ite cData26925 cData27005 cData27010)

def cData27012 : TypedTerm cData26922 cData4 :=
  (.mul cData26924 cData27011)

def cData27013 : TypedTerm cData26920 cData4 :=
  (.sum cData26921 cData27012)

def cData27014 : TypedTerm cData26913 cData6 :=
  (.lam cData27013)

def cData27015 : TypedFormula cData26913 :=
  (.eq cData26956 cData27014)

def cData27016 : TypedFormula cData26913 :=
  (.imp cData26950 cData27015)

def cData27017 : TypedFormula cData26912 :=
  (.all cData16 cData27016)

def cData27018 : TypedFormula cData26675 :=
  (.all cData8 cData27017)

def cData27019 : TypedFormula cData26675 :=
  (.conj cData26911 cData27018)

def cData27020 : TypedFormula cData26675 :=
  (.conj cData26880 cData27019)

def cData27021 : TypedFormula cData26675 :=
  (.conj cData26877 cData27020)

def cData27022 : TypedFormula cData26675 :=
  (.conj cData26874 cData27021)

def cData27023 : TypedFormula cData26675 :=
  (.conj cData26813 cData27022)

def cData27024 : TypedFormula cData13740 :=
  (.ex cData5 cData27023)

def cData27025 : TypedFormula cData13740 :=
  (.conj cData26790 cData27024)

def cData27026 : TypedFormula cData13740 :=
  (.conj cData26766 cData27025)

def cData27027 : TypedTerm cData13740 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData27028 : TypedTerm cData13740 cData4 :=
  (.fst cData27027)

def cData27029 : TypedTerm cData13740 cData4 :=
  (.mul cData26782 cData27028)

def cData27030 : TypedTerm cData13740 cData4 :=
  (.snd cData27027)

def cData27031 : TypedTerm cData13740 cData4 :=
  (.mul cData26785 cData27030)

def cData27032 : TypedTerm cData13740 cData4 :=
  (.add cData27029 cData27031)

def cData27033 : TypedFormula cData13740 :=
  (.eq cData27032 cData26665)

def cData27034 : TypedTerm cData13740 cData4 :=
  (.mul cData26781 cData27030)

def cData27035 : TypedTerm cData13740 cData4 :=
  (.mul cData26784 cData27028)

def cData27036 : TypedTerm cData13740 cData4 :=
  (.neg cData27035)

def cData27037 : TypedTerm cData13740 cData4 :=
  (.add cData27034 cData27036)

def cData27038 : TypedFormula cData13740 :=
  (.eq cData27037 cData26775)

def cData27039 : TypedFormula cData13740 :=
  (.conj cData27033 cData27038)

def cData27040 : TypedTerm cData26675 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27041 : TypedFormula cData26675 :=
  (.eq cData26797 cData27040)

def cData27042 : TypedFormula cData26675 :=
  (.imp cData26813 cData27041)

def cData27043 : TypedFormula cData13740 :=
  (.all cData5 cData27042)

def cData27044 : TypedFormula cData13740 :=
  (.conj cData27039 cData27043)

def cData27045 : TypedTerm cData26713 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData27046 : TypedTerm cData26713 cData11 :=
  (.snd cData27045)

def cData27047 : TypedTerm cData26713 cData10 :=
  (.snd cData27046)

def cData27048 : TypedTerm cData26713 cData9 :=
  (.snd cData27047)

def cData27049 : TypedTerm cData26713 cData6 :=
  (.app cData27048 cData26718)

def cData27050 : TypedFormula cData26713 :=
  (.eq cData27049 cData26763)

def cData27051 : TypedFormula cData26712 :=
  (.ex cData16 cData27050)

def cData27052 : TypedFormula cData13740 :=
  (.all cData8 cData27051)

def cData27053 : TypedFormula cData13740 :=
  (.conj cData27052 cData26790)

def cData27054 : List (TypedFormula cData13740) :=
  [cData26673, cData26711, cData26752, cData27026, cData27044, cData27053]

def cProof370 : P :=
  (.hyp 2)

theorem cAccepted370 : checkTyped inferRule cData13740 cData27054 cData26752 cProof370 = true :=
  by decide +kernel

def cData27055 : TypedTerm cData13740 cData8 :=
  (.bound .zero)

def cData27056 : Σ a, TypedTerm cData13740 a :=
  ⟨.index, cData27055⟩

def cProof371 : P :=
  (.allElim .index cData5532 cData5533 cProof370)

theorem cAccepted371 : checkTyped inferRule cData13740 cData27054 cData25982 cProof371 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData13740 cData27054 .index cData5532 cData5533 cData25982 cData26751 cData27056 cData27055 cProof370 (by rfl) (by rfl) (by rfl) cAccepted370 (by rfl))

def cData27057 : TypedTerm cData13741 cData4 :=
  (.mul cData26083 cData26080)

def cData27058 : TypedTerm cData13741 cData4 :=
  (.mul cData26091 cData26088)

def cData27059 : TypedTerm cData13741 cData4 :=
  (.add cData27057 cData27058)

def cData27060 : TypedTerm cData13741 cData4 :=
  .zero

def cData27061 : TypedFormula cData13741 :=
  (.eq cData27059 cData27060)

def cData27062 : TypedTerm cData13741 cData4 :=
  (.mul cData26078 cData26088)

def cData27063 : TypedTerm cData13741 cData4 :=
  (.mul cData26087 cData26080)

def cData27064 : TypedTerm cData13741 cData4 :=
  (.neg cData27063)

def cData27065 : TypedTerm cData13741 cData4 :=
  (.add cData27062 cData27064)

def cData27066 : TypedFormula cData13741 :=
  (.eq cData27065 cData26076)

def cData27067 : TypedFormula cData13741 :=
  (.conj cData27061 cData27066)

def cData27068 : TypedTerm cData13741 cData7 :=
  (.fst cData25971)

def cData27069 : TypedTerm cData26018 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27070 : TypedTerm cData26018 cData4 :=
  .one

def cData27071 : TypedTerm cData26018 cData4 :=
  (.star cData26064)

def cData27072 : TypedTerm cData26018 cData4 :=
  (.mul cData26044 cData27071)

def cData27073 : TypedTerm cData26018 cData4 :=
  (.star cData26066)

def cData27074 : TypedTerm cData26018 cData4 :=
  (.mul cData26050 cData27073)

def cData27075 : TypedTerm cData26018 cData4 :=
  (.add cData27072 cData27074)

def cData27076 : TypedTerm cData26018 cData4 :=
  (.add cData27070 cData27075)

def cData27077 : TypedTerm cData26018 cData4 :=
  (.mul cData27076 cData27076)

def cData27078 : TypedTerm cData26018 cData4 :=
  (.mul cData27077 cData27076)

def cData27079 : TypedTerm cData26018 cData4 :=
  (.neg cData27075)

def cData27080 : TypedTerm cData26018 cData4 :=
  (.add cData27070 cData27079)

def cData27081 : TypedTerm cData26018 cData4 :=
  (.mul cData27080 cData27080)

def cData27082 : TypedTerm cData26018 cData4 :=
  (.mul cData27081 cData27080)

def cData27083 : TypedTerm cData26018 cData4 :=
  (.inv cData27082)

def cData27084 : TypedTerm cData26018 cData4 :=
  (.ite cData27069 cData27078 cData27083)

def cData27085 : TypedTerm cData13748 cData6 :=
  (.lam cData27084)

def cData27086 : TypedTerm cData13741 cData7 :=
  (.lam cData27085)

def cData27087 : TypedFormula cData13741 :=
  (.eq cData27068 cData27086)

def cData27088 : TypedTerm cData13741 cData4 :=
  (.star cData26076)

def cData27089 : TypedTerm cData13741 cData4 :=
  (.mul cData27088 cData26076)

def cData27090 : TypedTerm cData13741 cData4 :=
  .one

def cData27091 : TypedFormula cData13741 :=
  (.eq cData27089 cData27090)

def cData27092 : TypedTerm cData13741 cData4 :=
  (.mul cData26083 cData26078)

def cData27093 : TypedTerm cData13741 cData4 :=
  (.mul cData26091 cData26087)

def cData27094 : TypedTerm cData13741 cData4 :=
  (.add cData27092 cData27093)

def cData27095 : TypedFormula cData13741 :=
  (.eq cData27094 cData27090)

def cData27096 : TypedFormula cData13741 :=
  (.conj cData27091 cData27095)

def cData27097 : TypedFormula cData13741 :=
  (.conj cData27087 cData27096)

def cData27098 : List Ty :=
  [cData16, cData8, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27099 : TypedTerm cData27098 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData27100 : TypedTerm cData27098 cData11 :=
  (.snd cData27099)

def cData27101 : TypedTerm cData27098 cData10 :=
  (.snd cData27100)

def cData27102 : TypedTerm cData27098 cData9 :=
  (.snd cData27101)

def cData27103 : TypedTerm cData27098 cData8 :=
  (.bound (.succ .zero))

def cData27104 : TypedTerm cData27098 cData6 :=
  (.app cData27102 cData27103)

def cData27105 : List Ty :=
  [cData5, cData16, cData8, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27106 : TypedTerm cData27105 cData16 :=
  (.bound (.succ .zero))

def cData27107 : List Ty :=
  [cData15, cData5, cData16, cData8, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27108 : TypedTerm cData27107 cData15 :=
  (.bound .zero)

def cData27109 : TypedTerm cData27107 cData4 :=
  (.fst cData27108)

def cData27110 : TypedTerm cData27107 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData27111 : TypedTerm cData27107 cData4 :=
  .one

def cData27112 : TypedTerm cData27107 cData5 :=
  (.bound (.succ .zero))

def cData27113 : TypedTerm cData27107 cData4 :=
  (.fst cData27112)

def cData27114 : TypedTerm cData27107 cData5 :=
  (.snd cData27108)

def cData27115 : TypedTerm cData27107 cData4 :=
  (.fst cData27114)

def cData27116 : TypedTerm cData27107 cData4 :=
  (.star cData27115)

def cData27117 : TypedTerm cData27107 cData4 :=
  (.mul cData27113 cData27116)

def cData27118 : TypedTerm cData27107 cData4 :=
  (.snd cData27112)

def cData27119 : TypedTerm cData27107 cData4 :=
  (.snd cData27114)

def cData27120 : TypedTerm cData27107 cData4 :=
  (.star cData27119)

def cData27121 : TypedTerm cData27107 cData4 :=
  (.mul cData27118 cData27120)

def cData27122 : TypedTerm cData27107 cData4 :=
  (.add cData27117 cData27121)

def cData27123 : TypedTerm cData27107 cData4 :=
  (.add cData27111 cData27122)

def cData27124 : TypedTerm cData27107 cData4 :=
  (.mul cData27123 cData27123)

def cData27125 : TypedTerm cData27107 cData4 :=
  (.mul cData27124 cData27123)

def cData27126 : TypedTerm cData27107 cData4 :=
  (.neg cData27122)

def cData27127 : TypedTerm cData27107 cData4 :=
  (.add cData27111 cData27126)

def cData27128 : TypedTerm cData27107 cData4 :=
  (.mul cData27127 cData27127)

def cData27129 : TypedTerm cData27107 cData4 :=
  (.mul cData27128 cData27127)

def cData27130 : TypedTerm cData27107 cData4 :=
  (.inv cData27129)

def cData27131 : TypedTerm cData27107 cData4 :=
  (.ite cData27110 cData27125 cData27130)

def cData27132 : TypedTerm cData27107 cData4 :=
  (.mul cData27109 cData27131)

def cData27133 : TypedTerm cData27105 cData4 :=
  (.sum cData27106 cData27132)

def cData27134 : TypedTerm cData27098 cData6 :=
  (.lam cData27133)

def cData27135 : TypedFormula cData27098 :=
  (.eq cData27104 cData27134)

def cData27136 : TypedFormula cData26113 :=
  (.ex cData16 cData27135)

def cData27137 : TypedFormula cData13741 :=
  (.all cData8 cData27136)

def cData27138 : TypedTerm cData27098 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData27139 : TypedTerm cData27098 cData12 :=
  (.snd cData27138)

def cData27140 : TypedTerm cData27098 cData11 :=
  (.snd cData27139)

def cData27141 : TypedTerm cData27098 cData10 :=
  (.snd cData27140)

def cData27142 : TypedTerm cData27098 cData9 :=
  (.snd cData27141)

def cData27143 : TypedTerm cData27098 cData6 :=
  (.app cData27142 cData27103)

def cData27144 : TypedTerm cData27107 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData27145 : TypedTerm cData27107 cData4 :=
  (.ite cData27144 cData27125 cData27130)

def cData27146 : TypedTerm cData27107 cData4 :=
  (.mul cData27109 cData27145)

def cData27147 : TypedTerm cData27105 cData4 :=
  (.sum cData27106 cData27146)

def cData27148 : TypedTerm cData27098 cData6 :=
  (.lam cData27147)

def cData27149 : TypedFormula cData27098 :=
  (.eq cData27143 cData27148)

def cData27150 : TypedFormula cData26113 :=
  (.ex cData16 cData27149)

def cData27151 : TypedFormula cData13741 :=
  (.all cData8 cData27150)

def cData27152 : TypedTerm cData13741 cData7 :=
  (.fst cData13742)

def cData27153 : TypedTerm cData26018 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData27154 : TypedTerm cData26018 cData4 :=
  (.ite cData27153 cData27078 cData27083)

def cData27155 : TypedTerm cData13748 cData6 :=
  (.lam cData27154)

def cData27156 : TypedTerm cData13741 cData7 :=
  (.lam cData27155)

def cData27157 : TypedFormula cData13741 :=
  (.eq cData27152 cData27156)

def cData27158 : TypedTerm cData13741 cData4 :=
  (.fst cData13743)

def cData27159 : TypedTerm cData13741 cData4 :=
  (.star cData27158)

def cData27160 : TypedTerm cData13741 cData4 :=
  (.mul cData27159 cData27158)

def cData27161 : TypedFormula cData13741 :=
  (.eq cData27160 cData27090)

def cData27162 : TypedTerm cData13741 cData5 :=
  (.fst cData13744)

def cData27163 : TypedTerm cData13741 cData4 :=
  (.fst cData27162)

def cData27164 : TypedTerm cData13741 cData4 :=
  (.star cData27163)

def cData27165 : TypedTerm cData13741 cData4 :=
  (.mul cData27164 cData27163)

def cData27166 : TypedTerm cData13741 cData4 :=
  (.snd cData27162)

def cData27167 : TypedTerm cData13741 cData4 :=
  (.star cData27166)

def cData27168 : TypedTerm cData13741 cData4 :=
  (.mul cData27167 cData27166)

def cData27169 : TypedTerm cData13741 cData4 :=
  (.add cData27165 cData27168)

def cData27170 : TypedFormula cData13741 :=
  (.eq cData27169 cData27090)

def cData27171 : TypedFormula cData13741 :=
  (.conj cData27161 cData27170)

def cData27172 : TypedFormula cData13741 :=
  (.conj cData27157 cData27171)

def cData27173 : TypedTerm cData13748 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData27174 : TypedTerm cData13748 cData11 :=
  (.snd cData27173)

def cData27175 : TypedTerm cData13748 cData10 :=
  (.snd cData27174)

def cData27176 : TypedTerm cData13748 cData5 :=
  (.fst cData27175)

def cData27177 : TypedTerm cData13748 cData4 :=
  (.fst cData27176)

def cData27178 : TypedTerm cData13748 cData4 :=
  (.star cData27177)

def cData27179 : TypedTerm cData13748 cData5 :=
  (.bound .zero)

def cData27180 : TypedTerm cData13748 cData4 :=
  (.fst cData27179)

def cData27181 : TypedTerm cData13748 cData4 :=
  (.mul cData27178 cData27180)

def cData27182 : TypedTerm cData13748 cData4 :=
  (.snd cData27176)

def cData27183 : TypedTerm cData13748 cData4 :=
  (.star cData27182)

def cData27184 : TypedTerm cData13748 cData4 :=
  (.snd cData27179)

def cData27185 : TypedTerm cData13748 cData4 :=
  (.mul cData27183 cData27184)

def cData27186 : TypedTerm cData13748 cData4 :=
  (.add cData27181 cData27185)

def cData27187 : TypedTerm cData13748 cData4 :=
  .zero

def cData27188 : TypedFormula cData13748 :=
  (.eq cData27186 cData27187)

def cData27189 : TypedTerm cData13748 cData4 :=
  (.mul cData27177 cData27184)

def cData27190 : TypedTerm cData13748 cData4 :=
  (.mul cData27182 cData27180)

def cData27191 : TypedTerm cData13748 cData4 :=
  (.neg cData27190)

def cData27192 : TypedTerm cData13748 cData4 :=
  (.add cData27189 cData27191)

def cData27193 : TypedTerm cData13748 cData4 :=
  (.fst cData27174)

def cData27194 : TypedFormula cData13748 :=
  (.eq cData27192 cData27193)

def cData27195 : TypedFormula cData13748 :=
  (.conj cData27188 cData27194)

def cData27196 : TypedTerm cData13748 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27197 : TypedTerm cData13748 cData7 :=
  (.fst cData27196)

def cData27198 : List Ty :=
  [cData5, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27199 : TypedTerm cData27198 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData27200 : TypedTerm cData27198 cData7 :=
  (.fst cData27199)

def cData27201 : TypedTerm cData27198 cData11 :=
  (.snd cData27199)

def cData27202 : TypedTerm cData27198 cData10 :=
  (.snd cData27201)

def cData27203 : TypedTerm cData27198 cData5 :=
  (.fst cData27202)

def cData27204 : TypedTerm cData27198 cData4 :=
  (.fst cData27203)

def cData27205 : TypedTerm cData27198 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData27206 : TypedTerm cData27198 cData4 :=
  (.fst cData27205)

def cData27207 : TypedTerm cData27198 cData4 :=
  (.star cData27206)

def cData27208 : TypedTerm cData27198 cData4 :=
  (.mul cData27204 cData27207)

def cData27209 : TypedTerm cData27198 cData4 :=
  (.star cData27204)

def cData27210 : TypedTerm cData27198 cData4 :=
  (.mul cData27206 cData27209)

def cData27211 : TypedTerm cData27198 cData4 :=
  (.neg cData27210)

def cData27212 : TypedTerm cData27198 cData4 :=
  (.add cData27208 cData27211)

def cData27213 : TypedTerm cData27198 cData4 :=
  (.snd cData27203)

def cData27214 : TypedTerm cData27198 cData4 :=
  (.snd cData27205)

def cData27215 : TypedTerm cData27198 cData4 :=
  (.star cData27214)

def cData27216 : TypedTerm cData27198 cData4 :=
  (.mul cData27213 cData27215)

def cData27217 : TypedTerm cData27198 cData4 :=
  (.star cData27213)

def cData27218 : TypedTerm cData27198 cData4 :=
  (.mul cData27214 cData27217)

def cData27219 : TypedTerm cData27198 cData4 :=
  (.neg cData27218)

def cData27220 : TypedTerm cData27198 cData4 :=
  (.add cData27216 cData27219)

def cData27221 : TypedTerm cData27198 cData4 :=
  (.add cData27212 cData27220)

def cData27222 : TypedTerm cData27198 cData4 :=
  (.add cData27212 cData27221)

def cData27223 : TypedTerm cData27198 cData5 :=
  (.bound (.succ .zero))

def cData27224 : TypedTerm cData27198 cData4 :=
  (.fst cData27223)

def cData27225 : TypedTerm cData27198 cData4 :=
  (.mul cData27222 cData27224)

def cData27226 : TypedTerm cData27198 cData4 :=
  (.mul cData27204 cData27215)

def cData27227 : TypedTerm cData27198 cData4 :=
  (.mul cData27206 cData27217)

def cData27228 : TypedTerm cData27198 cData4 :=
  (.neg cData27227)

def cData27229 : TypedTerm cData27198 cData4 :=
  (.add cData27226 cData27228)

def cData27230 : TypedTerm cData27198 cData4 :=
  (.snd cData27223)

def cData27231 : TypedTerm cData27198 cData4 :=
  (.mul cData27229 cData27230)

def cData27232 : TypedTerm cData27198 cData4 :=
  (.add cData27225 cData27231)

def cData27233 : TypedTerm cData27198 cData4 :=
  (.mul cData27213 cData27207)

def cData27234 : TypedTerm cData27198 cData4 :=
  (.mul cData27214 cData27209)

def cData27235 : TypedTerm cData27198 cData4 :=
  (.neg cData27234)

def cData27236 : TypedTerm cData27198 cData4 :=
  (.add cData27233 cData27235)

def cData27237 : TypedTerm cData27198 cData4 :=
  (.mul cData27236 cData27224)

def cData27238 : TypedTerm cData27198 cData4 :=
  (.add cData27220 cData27221)

def cData27239 : TypedTerm cData27198 cData4 :=
  (.mul cData27238 cData27230)

def cData27240 : TypedTerm cData27198 cData4 :=
  (.add cData27237 cData27239)

def cData27241 : TypedTerm cData27198 cData5 :=
  (.pair cData27232 cData27240)

def cData27242 : TypedTerm cData27198 cData6 :=
  (.app cData27200 cData27241)

def cData27243 : TypedTerm cData27198 cData5 :=
  (.bound .zero)

def cData27244 : TypedTerm cData27198 cData4 :=
  (.fst cData27243)

def cData27245 : TypedTerm cData27198 cData4 :=
  (.mul cData27222 cData27244)

def cData27246 : TypedTerm cData27198 cData4 :=
  (.snd cData27243)

def cData27247 : TypedTerm cData27198 cData4 :=
  (.mul cData27229 cData27246)

def cData27248 : TypedTerm cData27198 cData4 :=
  (.add cData27245 cData27247)

def cData27249 : TypedTerm cData27198 cData4 :=
  (.mul cData27236 cData27244)

def cData27250 : TypedTerm cData27198 cData4 :=
  (.mul cData27238 cData27246)

def cData27251 : TypedTerm cData27198 cData4 :=
  (.add cData27249 cData27250)

def cData27252 : TypedTerm cData27198 cData5 :=
  (.pair cData27248 cData27251)

def cData27253 : TypedTerm cData27198 cData4 :=
  (.app cData27242 cData27252)

def cData27254 : TypedTerm cData26018 cData6 :=
  (.lam cData27253)

def cData27255 : TypedTerm cData13748 cData7 :=
  (.lam cData27254)

def cData27256 : TypedFormula cData13748 :=
  (.eq cData27197 cData27255)

def cData27257 : TypedTerm cData13748 cData12 :=
  (.snd cData27196)

def cData27258 : TypedTerm cData13748 cData7 :=
  (.fst cData27257)

def cData27259 : TypedFormula cData13748 :=
  (.eq cData27258 cData27197)

def cData27260 : TypedTerm cData13748 cData11 :=
  (.snd cData27257)

def cData27261 : TypedTerm cData13748 cData4 :=
  (.fst cData27260)

def cData27262 : TypedFormula cData13748 :=
  (.eq cData27261 cData27193)

def cData27263 : TypedTerm cData13748 cData10 :=
  (.snd cData27260)

def cData27264 : TypedTerm cData13748 cData5 :=
  (.fst cData27263)

def cData27265 : TypedTerm cData13748 cData4 :=
  (.star cData27180)

def cData27266 : TypedTerm cData13748 cData4 :=
  (.mul cData27177 cData27265)

def cData27267 : TypedTerm cData13748 cData4 :=
  (.mul cData27180 cData27178)

def cData27268 : TypedTerm cData13748 cData4 :=
  (.neg cData27267)

def cData27269 : TypedTerm cData13748 cData4 :=
  (.add cData27266 cData27268)

def cData27270 : TypedTerm cData13748 cData4 :=
  (.star cData27184)

def cData27271 : TypedTerm cData13748 cData4 :=
  (.mul cData27182 cData27270)

def cData27272 : TypedTerm cData13748 cData4 :=
  (.mul cData27184 cData27183)

def cData27273 : TypedTerm cData13748 cData4 :=
  (.neg cData27272)

def cData27274 : TypedTerm cData13748 cData4 :=
  (.add cData27271 cData27273)

def cData27275 : TypedTerm cData13748 cData4 :=
  (.add cData27269 cData27274)

def cData27276 : TypedTerm cData13748 cData4 :=
  (.add cData27269 cData27275)

def cData27277 : TypedTerm cData13748 cData4 :=
  (.mul cData27276 cData27177)

def cData27278 : TypedTerm cData13748 cData4 :=
  (.mul cData27177 cData27270)

def cData27279 : TypedTerm cData13748 cData4 :=
  (.mul cData27180 cData27183)

def cData27280 : TypedTerm cData13748 cData4 :=
  (.neg cData27279)

def cData27281 : TypedTerm cData13748 cData4 :=
  (.add cData27278 cData27280)

def cData27282 : TypedTerm cData13748 cData4 :=
  (.mul cData27281 cData27182)

def cData27283 : TypedTerm cData13748 cData4 :=
  (.add cData27277 cData27282)

def cData27284 : TypedTerm cData13748 cData4 :=
  (.mul cData27182 cData27265)

def cData27285 : TypedTerm cData13748 cData4 :=
  (.mul cData27184 cData27178)

def cData27286 : TypedTerm cData13748 cData4 :=
  (.neg cData27285)

def cData27287 : TypedTerm cData13748 cData4 :=
  (.add cData27284 cData27286)

def cData27288 : TypedTerm cData13748 cData4 :=
  (.mul cData27287 cData27177)

def cData27289 : TypedTerm cData13748 cData4 :=
  (.add cData27274 cData27275)

def cData27290 : TypedTerm cData13748 cData4 :=
  (.mul cData27289 cData27182)

def cData27291 : TypedTerm cData13748 cData4 :=
  (.add cData27288 cData27290)

def cData27292 : TypedTerm cData13748 cData5 :=
  (.pair cData27283 cData27291)

def cData27293 : TypedFormula cData13748 :=
  (.eq cData27264 cData27292)

def cData27294 : List Ty :=
  [cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27295 : List Ty :=
  [cData16, cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27296 : TypedTerm cData27295 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData27297 : TypedTerm cData27295 cData11 :=
  (.snd cData27296)

def cData27298 : TypedTerm cData27295 cData10 :=
  (.snd cData27297)

def cData27299 : TypedTerm cData27295 cData9 :=
  (.snd cData27298)

def cData27300 : TypedTerm cData27295 cData8 :=
  (.bound (.succ .zero))

def cData27301 : TypedTerm cData27295 cData6 :=
  (.app cData27299 cData27300)

def cData27302 : List Ty :=
  [cData5, cData16, cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27303 : TypedTerm cData27302 cData16 :=
  (.bound (.succ .zero))

def cData27304 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27305 : TypedTerm cData27304 cData15 :=
  (.bound .zero)

def cData27306 : TypedTerm cData27304 cData4 :=
  (.fst cData27305)

def cData27307 : TypedTerm cData27304 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData27308 : TypedTerm cData27304 cData4 :=
  .one

def cData27309 : TypedTerm cData27304 cData5 :=
  (.bound (.succ .zero))

def cData27310 : TypedTerm cData27304 cData4 :=
  (.fst cData27309)

def cData27311 : TypedTerm cData27304 cData5 :=
  (.snd cData27305)

def cData27312 : TypedTerm cData27304 cData4 :=
  (.fst cData27311)

def cData27313 : TypedTerm cData27304 cData4 :=
  (.star cData27312)

def cData27314 : TypedTerm cData27304 cData4 :=
  (.mul cData27310 cData27313)

def cData27315 : TypedTerm cData27304 cData4 :=
  (.snd cData27309)

def cData27316 : TypedTerm cData27304 cData4 :=
  (.snd cData27311)

def cData27317 : TypedTerm cData27304 cData4 :=
  (.star cData27316)

def cData27318 : TypedTerm cData27304 cData4 :=
  (.mul cData27315 cData27317)

def cData27319 : TypedTerm cData27304 cData4 :=
  (.add cData27314 cData27318)

def cData27320 : TypedTerm cData27304 cData4 :=
  (.add cData27308 cData27319)

def cData27321 : TypedTerm cData27304 cData4 :=
  (.mul cData27320 cData27320)

def cData27322 : TypedTerm cData27304 cData4 :=
  (.mul cData27321 cData27320)

def cData27323 : TypedTerm cData27304 cData4 :=
  (.neg cData27319)

def cData27324 : TypedTerm cData27304 cData4 :=
  (.add cData27308 cData27323)

def cData27325 : TypedTerm cData27304 cData4 :=
  (.mul cData27324 cData27324)

def cData27326 : TypedTerm cData27304 cData4 :=
  (.mul cData27325 cData27324)

def cData27327 : TypedTerm cData27304 cData4 :=
  (.inv cData27326)

def cData27328 : TypedTerm cData27304 cData4 :=
  (.ite cData27307 cData27322 cData27327)

def cData27329 : TypedTerm cData27304 cData4 :=
  (.mul cData27306 cData27328)

def cData27330 : TypedTerm cData27302 cData4 :=
  (.sum cData27303 cData27329)

def cData27331 : TypedTerm cData27295 cData6 :=
  (.lam cData27330)

def cData27332 : TypedFormula cData27295 :=
  (.eq cData27301 cData27331)

def cData27333 : TypedTerm cData27295 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData27334 : TypedTerm cData27295 cData12 :=
  (.snd cData27333)

def cData27335 : TypedTerm cData27295 cData11 :=
  (.snd cData27334)

def cData27336 : TypedTerm cData27295 cData10 :=
  (.snd cData27335)

def cData27337 : TypedTerm cData27295 cData9 :=
  (.snd cData27336)

def cData27338 : TypedTerm cData27295 cData6 :=
  (.app cData27337 cData27300)

def cData27339 : TypedTerm cData27304 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData27340 : TypedTerm cData27304 cData11 :=
  (.snd cData27339)

def cData27341 : TypedTerm cData27304 cData10 :=
  (.snd cData27340)

def cData27342 : TypedTerm cData27304 cData5 :=
  (.fst cData27341)

def cData27343 : TypedTerm cData27304 cData4 :=
  (.fst cData27342)

def cData27344 : TypedTerm cData27304 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData27345 : TypedTerm cData27304 cData4 :=
  (.fst cData27344)

def cData27346 : TypedTerm cData27304 cData4 :=
  (.star cData27345)

def cData27347 : TypedTerm cData27304 cData4 :=
  (.mul cData27343 cData27346)

def cData27348 : TypedTerm cData27304 cData4 :=
  (.star cData27343)

def cData27349 : TypedTerm cData27304 cData4 :=
  (.mul cData27345 cData27348)

def cData27350 : TypedTerm cData27304 cData4 :=
  (.neg cData27349)

def cData27351 : TypedTerm cData27304 cData4 :=
  (.add cData27347 cData27350)

def cData27352 : TypedTerm cData27304 cData4 :=
  (.snd cData27342)

def cData27353 : TypedTerm cData27304 cData4 :=
  (.snd cData27344)

def cData27354 : TypedTerm cData27304 cData4 :=
  (.star cData27353)

def cData27355 : TypedTerm cData27304 cData4 :=
  (.mul cData27352 cData27354)

def cData27356 : TypedTerm cData27304 cData4 :=
  (.star cData27352)

def cData27357 : TypedTerm cData27304 cData4 :=
  (.mul cData27353 cData27356)

def cData27358 : TypedTerm cData27304 cData4 :=
  (.neg cData27357)

def cData27359 : TypedTerm cData27304 cData4 :=
  (.add cData27355 cData27358)

def cData27360 : TypedTerm cData27304 cData4 :=
  (.add cData27351 cData27359)

def cData27361 : TypedTerm cData27304 cData4 :=
  (.add cData27351 cData27360)

def cData27362 : TypedTerm cData27304 cData4 :=
  (.mul cData27361 cData27312)

def cData27363 : TypedTerm cData27304 cData4 :=
  (.mul cData27343 cData27354)

def cData27364 : TypedTerm cData27304 cData4 :=
  (.mul cData27345 cData27356)

def cData27365 : TypedTerm cData27304 cData4 :=
  (.neg cData27364)

def cData27366 : TypedTerm cData27304 cData4 :=
  (.add cData27363 cData27365)

def cData27367 : TypedTerm cData27304 cData4 :=
  (.mul cData27366 cData27316)

def cData27368 : TypedTerm cData27304 cData4 :=
  (.add cData27362 cData27367)

def cData27369 : TypedTerm cData27304 cData4 :=
  (.mul cData27352 cData27346)

def cData27370 : TypedTerm cData27304 cData4 :=
  (.mul cData27353 cData27348)

def cData27371 : TypedTerm cData27304 cData4 :=
  (.neg cData27370)

def cData27372 : TypedTerm cData27304 cData4 :=
  (.add cData27369 cData27371)

def cData27373 : TypedTerm cData27304 cData4 :=
  (.mul cData27372 cData27312)

def cData27374 : TypedTerm cData27304 cData4 :=
  (.add cData27359 cData27360)

def cData27375 : TypedTerm cData27304 cData4 :=
  (.mul cData27374 cData27316)

def cData27376 : TypedTerm cData27304 cData4 :=
  (.add cData27373 cData27375)

def cData27377 : TypedTerm cData27304 cData5 :=
  (.pair cData27368 cData27376)

def cData27378 : TypedTerm cData27304 cData4 :=
  (.fst cData27377)

def cData27379 : TypedTerm cData27304 cData4 :=
  (.star cData27378)

def cData27380 : TypedTerm cData27304 cData4 :=
  (.mul cData27310 cData27379)

def cData27381 : TypedTerm cData27304 cData4 :=
  (.snd cData27377)

def cData27382 : TypedTerm cData27304 cData4 :=
  (.star cData27381)

def cData27383 : TypedTerm cData27304 cData4 :=
  (.mul cData27315 cData27382)

def cData27384 : TypedTerm cData27304 cData4 :=
  (.add cData27380 cData27383)

def cData27385 : TypedTerm cData27304 cData4 :=
  (.add cData27308 cData27384)

def cData27386 : TypedTerm cData27304 cData4 :=
  (.mul cData27385 cData27385)

def cData27387 : TypedTerm cData27304 cData4 :=
  (.mul cData27386 cData27385)

def cData27388 : TypedTerm cData27304 cData4 :=
  (.neg cData27384)

def cData27389 : TypedTerm cData27304 cData4 :=
  (.add cData27308 cData27388)

def cData27390 : TypedTerm cData27304 cData4 :=
  (.mul cData27389 cData27389)

def cData27391 : TypedTerm cData27304 cData4 :=
  (.mul cData27390 cData27389)

def cData27392 : TypedTerm cData27304 cData4 :=
  (.inv cData27391)

def cData27393 : TypedTerm cData27304 cData4 :=
  (.ite cData27307 cData27387 cData27392)

def cData27394 : TypedTerm cData27304 cData4 :=
  (.mul cData27306 cData27393)

def cData27395 : TypedTerm cData27302 cData4 :=
  (.sum cData27303 cData27394)

def cData27396 : TypedTerm cData27295 cData6 :=
  (.lam cData27395)

def cData27397 : TypedFormula cData27295 :=
  (.eq cData27338 cData27396)

def cData27398 : TypedFormula cData27295 :=
  (.imp cData27332 cData27397)

def cData27399 : TypedFormula cData27294 :=
  (.all cData16 cData27398)

def cData27400 : TypedFormula cData13748 :=
  (.all cData8 cData27399)

def cData27401 : TypedFormula cData13748 :=
  (.conj cData27293 cData27400)

def cData27402 : TypedFormula cData13748 :=
  (.conj cData27262 cData27401)

def cData27403 : TypedFormula cData13748 :=
  (.conj cData27259 cData27402)

def cData27404 : TypedFormula cData13748 :=
  (.conj cData27256 cData27403)

def cData27405 : TypedFormula cData13748 :=
  (.conj cData27195 cData27404)

def cData27406 : TypedFormula cData13741 :=
  (.ex cData5 cData27405)

def cData27407 : TypedFormula cData13741 :=
  (.conj cData27172 cData27406)

def cData27408 : TypedFormula cData13741 :=
  (.conj cData27151 cData27407)

def cData27409 : TypedTerm cData13741 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27410 : TypedTerm cData13741 cData4 :=
  (.fst cData27409)

def cData27411 : TypedTerm cData13741 cData4 :=
  (.mul cData27164 cData27410)

def cData27412 : TypedTerm cData13741 cData4 :=
  (.snd cData27409)

def cData27413 : TypedTerm cData13741 cData4 :=
  (.mul cData27167 cData27412)

def cData27414 : TypedTerm cData13741 cData4 :=
  (.add cData27411 cData27413)

def cData27415 : TypedFormula cData13741 :=
  (.eq cData27414 cData27060)

def cData27416 : TypedTerm cData13741 cData4 :=
  (.mul cData27163 cData27412)

def cData27417 : TypedTerm cData13741 cData4 :=
  (.mul cData27166 cData27410)

def cData27418 : TypedTerm cData13741 cData4 :=
  (.neg cData27417)

def cData27419 : TypedTerm cData13741 cData4 :=
  (.add cData27416 cData27418)

def cData27420 : TypedFormula cData13741 :=
  (.eq cData27419 cData27158)

def cData27421 : TypedFormula cData13741 :=
  (.conj cData27415 cData27420)

def cData27422 : TypedTerm cData13748 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData27423 : TypedFormula cData13748 :=
  (.eq cData27179 cData27422)

def cData27424 : TypedFormula cData13748 :=
  (.imp cData27195 cData27423)

def cData27425 : TypedFormula cData13741 :=
  (.all cData5 cData27424)

def cData27426 : TypedFormula cData13741 :=
  (.conj cData27421 cData27425)

def cData27427 : TypedTerm cData27098 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData27428 : TypedTerm cData27098 cData11 :=
  (.snd cData27427)

def cData27429 : TypedTerm cData27098 cData10 :=
  (.snd cData27428)

def cData27430 : TypedTerm cData27098 cData9 :=
  (.snd cData27429)

def cData27431 : TypedTerm cData27098 cData6 :=
  (.app cData27430 cData27103)

def cData27432 : TypedFormula cData27098 :=
  (.eq cData27431 cData27148)

def cData27433 : TypedFormula cData26113 :=
  (.ex cData16 cData27432)

def cData27434 : TypedFormula cData13741 :=
  (.all cData8 cData27433)

def cData27435 : TypedFormula cData13741 :=
  (.conj cData27434 cData27172)

def cData27436 : List (TypedFormula cData13741) :=
  [cData25981, cData27067, cData27097, cData27137, cData27408, cData27426, cData27435]

def cData27437 : List Ty :=
  [cData16, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27438 : List Ty :=
  [cData5, cData16, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27439 : List Ty :=
  [cData5, cData5, cData16, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27440 : TypedTerm cData27439 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27441 : TypedTerm cData27439 cData7 :=
  (.fst cData27440)

def cData27442 : TypedTerm cData27439 cData11 :=
  (.snd cData27440)

def cData27443 : TypedTerm cData27439 cData10 :=
  (.snd cData27442)

def cData27444 : TypedTerm cData27439 cData5 :=
  (.fst cData27443)

def cData27445 : TypedTerm cData27439 cData4 :=
  (.fst cData27444)

def cData27446 : TypedTerm cData27439 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData27447 : TypedTerm cData27439 cData4 :=
  (.fst cData27446)

def cData27448 : TypedTerm cData27439 cData4 :=
  (.star cData27447)

def cData27449 : TypedTerm cData27439 cData4 :=
  (.mul cData27445 cData27448)

def cData27450 : TypedTerm cData27439 cData4 :=
  (.star cData27445)

def cData27451 : TypedTerm cData27439 cData4 :=
  (.mul cData27447 cData27450)

def cData27452 : TypedTerm cData27439 cData4 :=
  (.neg cData27451)

def cData27453 : TypedTerm cData27439 cData4 :=
  (.add cData27449 cData27452)

def cData27454 : TypedTerm cData27439 cData4 :=
  (.snd cData27444)

def cData27455 : TypedTerm cData27439 cData4 :=
  (.snd cData27446)

def cData27456 : TypedTerm cData27439 cData4 :=
  (.star cData27455)

def cData27457 : TypedTerm cData27439 cData4 :=
  (.mul cData27454 cData27456)

def cData27458 : TypedTerm cData27439 cData4 :=
  (.star cData27454)

def cData27459 : TypedTerm cData27439 cData4 :=
  (.mul cData27455 cData27458)

def cData27460 : TypedTerm cData27439 cData4 :=
  (.neg cData27459)

def cData27461 : TypedTerm cData27439 cData4 :=
  (.add cData27457 cData27460)

def cData27462 : TypedTerm cData27439 cData4 :=
  (.add cData27453 cData27461)

def cData27463 : TypedTerm cData27439 cData4 :=
  (.add cData27453 cData27462)

def cData27464 : TypedTerm cData27439 cData5 :=
  (.bound (.succ .zero))

def cData27465 : TypedTerm cData27439 cData4 :=
  (.fst cData27464)

def cData27466 : TypedTerm cData27439 cData4 :=
  (.mul cData27463 cData27465)

def cData27467 : TypedTerm cData27439 cData4 :=
  (.mul cData27445 cData27456)

def cData27468 : TypedTerm cData27439 cData4 :=
  (.mul cData27447 cData27458)

def cData27469 : TypedTerm cData27439 cData4 :=
  (.neg cData27468)

def cData27470 : TypedTerm cData27439 cData4 :=
  (.add cData27467 cData27469)

def cData27471 : TypedTerm cData27439 cData4 :=
  (.snd cData27464)

def cData27472 : TypedTerm cData27439 cData4 :=
  (.mul cData27470 cData27471)

def cData27473 : TypedTerm cData27439 cData4 :=
  (.add cData27466 cData27472)

def cData27474 : TypedTerm cData27439 cData4 :=
  (.mul cData27454 cData27448)

def cData27475 : TypedTerm cData27439 cData4 :=
  (.mul cData27455 cData27450)

def cData27476 : TypedTerm cData27439 cData4 :=
  (.neg cData27475)

def cData27477 : TypedTerm cData27439 cData4 :=
  (.add cData27474 cData27476)

def cData27478 : TypedTerm cData27439 cData4 :=
  (.mul cData27477 cData27465)

def cData27479 : TypedTerm cData27439 cData4 :=
  (.add cData27461 cData27462)

def cData27480 : TypedTerm cData27439 cData4 :=
  (.mul cData27479 cData27471)

def cData27481 : TypedTerm cData27439 cData4 :=
  (.add cData27478 cData27480)

def cData27482 : TypedTerm cData27439 cData5 :=
  (.pair cData27473 cData27481)

def cData27483 : TypedTerm cData27439 cData6 :=
  (.app cData27441 cData27482)

def cData27484 : TypedTerm cData27439 cData5 :=
  (.bound .zero)

def cData27485 : TypedTerm cData27439 cData4 :=
  (.fst cData27484)

def cData27486 : TypedTerm cData27439 cData4 :=
  (.mul cData27463 cData27485)

def cData27487 : TypedTerm cData27439 cData4 :=
  (.snd cData27484)

def cData27488 : TypedTerm cData27439 cData4 :=
  (.mul cData27470 cData27487)

def cData27489 : TypedTerm cData27439 cData4 :=
  (.add cData27486 cData27488)

def cData27490 : TypedTerm cData27439 cData4 :=
  (.mul cData27477 cData27485)

def cData27491 : TypedTerm cData27439 cData4 :=
  (.mul cData27479 cData27487)

def cData27492 : TypedTerm cData27439 cData4 :=
  (.add cData27490 cData27491)

def cData27493 : TypedTerm cData27439 cData5 :=
  (.pair cData27489 cData27492)

def cData27494 : TypedTerm cData27439 cData4 :=
  (.app cData27483 cData27493)

def cData27495 : TypedTerm cData27438 cData6 :=
  (.lam cData27494)

def cData27496 : TypedTerm cData27437 cData7 :=
  (.lam cData27495)

def cData27497 : TypedTerm cData27437 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData27498 : TypedTerm cData27437 cData11 :=
  (.snd cData27497)

def cData27499 : TypedTerm cData27437 cData4 :=
  (.fst cData27498)

def cData27500 : TypedTerm cData27437 cData10 :=
  (.snd cData27498)

def cData27501 : TypedTerm cData27437 cData5 :=
  (.fst cData27500)

def cData27502 : TypedTerm cData27437 cData4 :=
  (.fst cData27501)

def cData27503 : TypedTerm cData27437 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData27504 : TypedTerm cData27437 cData4 :=
  (.fst cData27503)

def cData27505 : TypedTerm cData27437 cData4 :=
  (.star cData27504)

def cData27506 : TypedTerm cData27437 cData4 :=
  (.mul cData27502 cData27505)

def cData27507 : TypedTerm cData27437 cData4 :=
  (.star cData27502)

def cData27508 : TypedTerm cData27437 cData4 :=
  (.mul cData27504 cData27507)

def cData27509 : TypedTerm cData27437 cData4 :=
  (.neg cData27508)

def cData27510 : TypedTerm cData27437 cData4 :=
  (.add cData27506 cData27509)

def cData27511 : TypedTerm cData27437 cData4 :=
  (.snd cData27501)

def cData27512 : TypedTerm cData27437 cData4 :=
  (.snd cData27503)

def cData27513 : TypedTerm cData27437 cData4 :=
  (.star cData27512)

def cData27514 : TypedTerm cData27437 cData4 :=
  (.mul cData27511 cData27513)

def cData27515 : TypedTerm cData27437 cData4 :=
  (.star cData27511)

def cData27516 : TypedTerm cData27437 cData4 :=
  (.mul cData27512 cData27515)

def cData27517 : TypedTerm cData27437 cData4 :=
  (.neg cData27516)

def cData27518 : TypedTerm cData27437 cData4 :=
  (.add cData27514 cData27517)

def cData27519 : TypedTerm cData27437 cData4 :=
  (.add cData27510 cData27518)

def cData27520 : TypedTerm cData27437 cData4 :=
  (.add cData27510 cData27519)

def cData27521 : TypedTerm cData27437 cData4 :=
  (.mul cData27520 cData27502)

def cData27522 : TypedTerm cData27437 cData4 :=
  (.mul cData27502 cData27513)

def cData27523 : TypedTerm cData27437 cData4 :=
  (.mul cData27504 cData27515)

def cData27524 : TypedTerm cData27437 cData4 :=
  (.neg cData27523)

def cData27525 : TypedTerm cData27437 cData4 :=
  (.add cData27522 cData27524)

def cData27526 : TypedTerm cData27437 cData4 :=
  (.mul cData27525 cData27511)

def cData27527 : TypedTerm cData27437 cData4 :=
  (.add cData27521 cData27526)

def cData27528 : TypedTerm cData27437 cData4 :=
  (.mul cData27511 cData27505)

def cData27529 : TypedTerm cData27437 cData4 :=
  (.mul cData27512 cData27507)

def cData27530 : TypedTerm cData27437 cData4 :=
  (.neg cData27529)

def cData27531 : TypedTerm cData27437 cData4 :=
  (.add cData27528 cData27530)

def cData27532 : TypedTerm cData27437 cData4 :=
  (.mul cData27531 cData27502)

def cData27533 : TypedTerm cData27437 cData4 :=
  (.add cData27518 cData27519)

def cData27534 : TypedTerm cData27437 cData4 :=
  (.mul cData27533 cData27511)

def cData27535 : TypedTerm cData27437 cData4 :=
  (.add cData27532 cData27534)

def cData27536 : TypedTerm cData27437 cData5 :=
  (.pair cData27527 cData27535)

def cData27537 : List Ty :=
  [cData8, cData16, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27538 : List Ty :=
  [cData5, cData8, cData16, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27539 : TypedTerm cData27538 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27540 : TypedTerm cData27538 cData11 :=
  (.snd cData27539)

def cData27541 : TypedTerm cData27538 cData10 :=
  (.snd cData27540)

def cData27542 : TypedTerm cData27538 cData9 :=
  (.snd cData27541)

def cData27543 : TypedTerm cData27538 cData8 :=
  (.bound (.succ .zero))

def cData27544 : TypedTerm cData27538 cData6 :=
  (.app cData27542 cData27543)

def cData27545 : TypedTerm cData27538 cData5 :=
  (.fst cData27541)

def cData27546 : TypedTerm cData27538 cData4 :=
  (.fst cData27545)

def cData27547 : TypedTerm cData27538 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData27548 : TypedTerm cData27538 cData4 :=
  (.fst cData27547)

def cData27549 : TypedTerm cData27538 cData4 :=
  (.star cData27548)

def cData27550 : TypedTerm cData27538 cData4 :=
  (.mul cData27546 cData27549)

def cData27551 : TypedTerm cData27538 cData4 :=
  (.star cData27546)

def cData27552 : TypedTerm cData27538 cData4 :=
  (.mul cData27548 cData27551)

def cData27553 : TypedTerm cData27538 cData4 :=
  (.neg cData27552)

def cData27554 : TypedTerm cData27538 cData4 :=
  (.add cData27550 cData27553)

def cData27555 : TypedTerm cData27538 cData4 :=
  (.snd cData27545)

def cData27556 : TypedTerm cData27538 cData4 :=
  (.snd cData27547)

def cData27557 : TypedTerm cData27538 cData4 :=
  (.star cData27556)

def cData27558 : TypedTerm cData27538 cData4 :=
  (.mul cData27555 cData27557)

def cData27559 : TypedTerm cData27538 cData4 :=
  (.star cData27555)

def cData27560 : TypedTerm cData27538 cData4 :=
  (.mul cData27556 cData27559)

def cData27561 : TypedTerm cData27538 cData4 :=
  (.neg cData27560)

def cData27562 : TypedTerm cData27538 cData4 :=
  (.add cData27558 cData27561)

def cData27563 : TypedTerm cData27538 cData4 :=
  (.add cData27554 cData27562)

def cData27564 : TypedTerm cData27538 cData4 :=
  (.add cData27554 cData27563)

def cData27565 : TypedTerm cData27538 cData4 :=
  (.star cData27564)

def cData27566 : TypedTerm cData27538 cData5 :=
  (.bound .zero)

def cData27567 : TypedTerm cData27538 cData4 :=
  (.fst cData27566)

def cData27568 : TypedTerm cData27538 cData4 :=
  (.mul cData27565 cData27567)

def cData27569 : TypedTerm cData27538 cData4 :=
  (.mul cData27555 cData27549)

def cData27570 : TypedTerm cData27538 cData4 :=
  (.mul cData27556 cData27551)

def cData27571 : TypedTerm cData27538 cData4 :=
  (.neg cData27570)

def cData27572 : TypedTerm cData27538 cData4 :=
  (.add cData27569 cData27571)

def cData27573 : TypedTerm cData27538 cData4 :=
  (.star cData27572)

def cData27574 : TypedTerm cData27538 cData4 :=
  (.snd cData27566)

def cData27575 : TypedTerm cData27538 cData4 :=
  (.mul cData27573 cData27574)

def cData27576 : TypedTerm cData27538 cData4 :=
  (.add cData27568 cData27575)

def cData27577 : TypedTerm cData27538 cData4 :=
  (.mul cData27546 cData27557)

def cData27578 : TypedTerm cData27538 cData4 :=
  (.mul cData27548 cData27559)

def cData27579 : TypedTerm cData27538 cData4 :=
  (.neg cData27578)

def cData27580 : TypedTerm cData27538 cData4 :=
  (.add cData27577 cData27579)

def cData27581 : TypedTerm cData27538 cData4 :=
  (.star cData27580)

def cData27582 : TypedTerm cData27538 cData4 :=
  (.mul cData27581 cData27567)

def cData27583 : TypedTerm cData27538 cData4 :=
  (.add cData27562 cData27563)

def cData27584 : TypedTerm cData27538 cData4 :=
  (.star cData27583)

def cData27585 : TypedTerm cData27538 cData4 :=
  (.mul cData27584 cData27574)

def cData27586 : TypedTerm cData27538 cData4 :=
  (.add cData27582 cData27585)

def cData27587 : TypedTerm cData27538 cData5 :=
  (.pair cData27576 cData27586)

def cData27588 : TypedTerm cData27538 cData4 :=
  (.app cData27544 cData27587)

def cData27589 : TypedTerm cData27537 cData6 :=
  (.lam cData27588)

def cData27590 : TypedTerm cData27437 cData9 :=
  (.lam cData27589)

def cData27591 : TypedTerm cData27437 cData10 :=
  (.pair cData27536 cData27590)

def cData27592 : TypedTerm cData27437 cData11 :=
  (.pair cData27499 cData27591)

def cData27593 : TypedTerm cData27437 cData12 :=
  (.pair cData27496 cData27592)

def cData27594 : TypedTerm cData27437 cData105 :=
  (.pair cData27496 cData27593)

def cData27595 : TypedTerm cData27437 cData12 :=
  (.snd cData27594)

def cData27596 : TypedTerm cData27437 cData11 :=
  (.snd cData27595)

def cData27597 : TypedTerm cData27437 cData10 :=
  (.snd cData27596)

def cData27598 : TypedTerm cData27437 cData9 :=
  (.snd cData27597)

def cData27599 : TypedTerm cData27437 cData8 :=
  (.bound (.succ (.succ .zero)))

def cData27600 : TypedTerm cData27437 cData6 :=
  (.app cData27598 cData27599)

def cData27601 : TypedTerm cData27438 cData16 :=
  (.bound (.succ .zero))

def cData27602 : List Ty :=
  [cData15, cData5, cData16, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27603 : TypedTerm cData27602 cData15 :=
  (.bound .zero)

def cData27604 : TypedTerm cData27602 cData4 :=
  (.fst cData27603)

def cData27605 : TypedTerm cData27602 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData27606 : TypedTerm cData27602 cData4 :=
  .one

def cData27607 : TypedTerm cData27602 cData5 :=
  (.bound (.succ .zero))

def cData27608 : TypedTerm cData27602 cData4 :=
  (.fst cData27607)

def cData27609 : TypedTerm cData27602 cData5 :=
  (.snd cData27603)

def cData27610 : TypedTerm cData27602 cData4 :=
  (.fst cData27609)

def cData27611 : TypedTerm cData27602 cData4 :=
  (.star cData27610)

def cData27612 : TypedTerm cData27602 cData4 :=
  (.mul cData27608 cData27611)

def cData27613 : TypedTerm cData27602 cData4 :=
  (.snd cData27607)

def cData27614 : TypedTerm cData27602 cData4 :=
  (.snd cData27609)

def cData27615 : TypedTerm cData27602 cData4 :=
  (.star cData27614)

def cData27616 : TypedTerm cData27602 cData4 :=
  (.mul cData27613 cData27615)

def cData27617 : TypedTerm cData27602 cData4 :=
  (.add cData27612 cData27616)

def cData27618 : TypedTerm cData27602 cData4 :=
  (.add cData27606 cData27617)

def cData27619 : TypedTerm cData27602 cData4 :=
  (.mul cData27618 cData27618)

def cData27620 : TypedTerm cData27602 cData4 :=
  (.mul cData27619 cData27618)

def cData27621 : TypedTerm cData27602 cData4 :=
  (.neg cData27617)

def cData27622 : TypedTerm cData27602 cData4 :=
  (.add cData27606 cData27621)

def cData27623 : TypedTerm cData27602 cData4 :=
  (.mul cData27622 cData27622)

def cData27624 : TypedTerm cData27602 cData4 :=
  (.mul cData27623 cData27622)

def cData27625 : TypedTerm cData27602 cData4 :=
  (.inv cData27624)

def cData27626 : TypedTerm cData27602 cData4 :=
  (.ite cData27605 cData27620 cData27625)

def cData27627 : TypedTerm cData27602 cData4 :=
  (.mul cData27604 cData27626)

def cData27628 : TypedTerm cData27438 cData4 :=
  (.sum cData27601 cData27627)

def cData27629 : TypedTerm cData27437 cData6 :=
  (.lam cData27628)

def cData27630 : TypedFormula cData27437 :=
  (.eq cData27600 cData27629)

def cData27631 : TypedFormula cData13741 :=
  (.ex cData16 cData27630)

def cData27632 : TypedTerm cData13750 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData27633 : TypedTerm cData13750 cData11 :=
  (.snd cData27632)

def cData27634 : TypedTerm cData13750 cData10 :=
  (.snd cData27633)

def cData27635 : TypedTerm cData13750 cData5 :=
  (.fst cData27634)

def cData27636 : TypedTerm cData13750 cData4 :=
  (.fst cData27635)

def cData27637 : TypedTerm cData13750 cData4 :=
  (.mul cData27636 cData13792)

def cData27638 : TypedTerm cData13750 cData4 :=
  (.star cData27636)

def cData27639 : TypedTerm cData13750 cData4 :=
  (.mul cData13791 cData27638)

def cData27640 : TypedTerm cData13750 cData4 :=
  (.neg cData27639)

def cData27641 : TypedTerm cData13750 cData4 :=
  (.add cData27637 cData27640)

def cData27642 : TypedTerm cData13750 cData4 :=
  (.snd cData27635)

def cData27643 : TypedTerm cData13750 cData4 :=
  (.mul cData27642 cData13800)

def cData27644 : TypedTerm cData13750 cData4 :=
  (.star cData27642)

def cData27645 : TypedTerm cData13750 cData4 :=
  (.mul cData13799 cData27644)

def cData27646 : TypedTerm cData13750 cData4 :=
  (.neg cData27645)

def cData27647 : TypedTerm cData13750 cData4 :=
  (.add cData27643 cData27646)

def cData27648 : TypedTerm cData13750 cData4 :=
  (.add cData27641 cData27647)

def cData27649 : TypedTerm cData13750 cData4 :=
  (.add cData27641 cData27648)

def cData27650 : TypedTerm cData13750 cData4 :=
  (.mul cData27649 cData13758)

def cData27651 : TypedTerm cData13750 cData4 :=
  (.mul cData27636 cData13800)

def cData27652 : TypedTerm cData13750 cData4 :=
  (.mul cData13791 cData27644)

def cData27653 : TypedTerm cData13750 cData4 :=
  (.neg cData27652)

def cData27654 : TypedTerm cData13750 cData4 :=
  (.add cData27651 cData27653)

def cData27655 : TypedTerm cData13750 cData4 :=
  (.mul cData27654 cData13762)

def cData27656 : TypedTerm cData13750 cData4 :=
  (.add cData27650 cData27655)

def cData27657 : TypedTerm cData13750 cData4 :=
  (.mul cData27642 cData13792)

def cData27658 : TypedTerm cData13750 cData4 :=
  (.mul cData13799 cData27638)

def cData27659 : TypedTerm cData13750 cData4 :=
  (.neg cData27658)

def cData27660 : TypedTerm cData13750 cData4 :=
  (.add cData27657 cData27659)

def cData27661 : TypedTerm cData13750 cData4 :=
  (.mul cData27660 cData13758)

def cData27662 : TypedTerm cData13750 cData4 :=
  (.add cData27647 cData27648)

def cData27663 : TypedTerm cData13750 cData4 :=
  (.mul cData27662 cData13762)

def cData27664 : TypedTerm cData13750 cData4 :=
  (.add cData27661 cData27663)

def cData27665 : TypedTerm cData13750 cData5 :=
  (.pair cData27656 cData27664)

def cData27666 : TypedTerm cData13750 cData15 :=
  (.pair cData13752 cData27665)

def cData27667 : TypedTerm cData13748 cData16 :=
  (.map cData13749 cData27666)

def cData27668 : TypedTerm cData13748 cData4 :=
  (.sum cData27667 cData25978)

def cData27669 : TypedTerm cData13741 cData6 :=
  (.lam cData27668)

def cData27670 : TypedFormula cData13741 :=
  (.eq cData26175 cData27669)

def cData27671 : TypedTerm cData13748 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData27672 : TypedTerm cData13748 cData11 :=
  (.snd cData27671)

def cData27673 : TypedTerm cData13748 cData10 :=
  (.snd cData27672)

def cData27674 : TypedTerm cData13748 cData9 :=
  (.snd cData27673)

def cData27675 : TypedTerm cData13748 cData8 :=
  (.bound (.succ (.succ .zero)))

def cData27676 : TypedTerm cData13748 cData6 :=
  (.app cData27674 cData27675)

def cData27677 : TypedTerm cData13748 cData5 :=
  (.fst cData27673)

def cData27678 : TypedTerm cData13748 cData4 :=
  (.fst cData27677)

def cData27679 : TypedTerm cData13748 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData27680 : TypedTerm cData13748 cData4 :=
  (.fst cData27679)

def cData27681 : TypedTerm cData13748 cData4 :=
  (.star cData27680)

def cData27682 : TypedTerm cData13748 cData4 :=
  (.mul cData27678 cData27681)

def cData27683 : TypedTerm cData13748 cData4 :=
  (.star cData27678)

def cData27684 : TypedTerm cData13748 cData4 :=
  (.mul cData27680 cData27683)

def cData27685 : TypedTerm cData13748 cData4 :=
  (.neg cData27684)

def cData27686 : TypedTerm cData13748 cData4 :=
  (.add cData27682 cData27685)

def cData27687 : TypedTerm cData13748 cData4 :=
  (.snd cData27677)

def cData27688 : TypedTerm cData13748 cData4 :=
  (.snd cData27679)

def cData27689 : TypedTerm cData13748 cData4 :=
  (.star cData27688)

def cData27690 : TypedTerm cData13748 cData4 :=
  (.mul cData27687 cData27689)

def cData27691 : TypedTerm cData13748 cData4 :=
  (.star cData27687)

def cData27692 : TypedTerm cData13748 cData4 :=
  (.mul cData27688 cData27691)

def cData27693 : TypedTerm cData13748 cData4 :=
  (.neg cData27692)

def cData27694 : TypedTerm cData13748 cData4 :=
  (.add cData27690 cData27693)

def cData27695 : TypedTerm cData13748 cData4 :=
  (.add cData27686 cData27694)

def cData27696 : TypedTerm cData13748 cData4 :=
  (.add cData27686 cData27695)

def cData27697 : TypedTerm cData13748 cData4 :=
  (.star cData27696)

def cData27698 : TypedTerm cData13748 cData4 :=
  (.mul cData27697 cData27180)

def cData27699 : TypedTerm cData13748 cData4 :=
  (.mul cData27687 cData27681)

def cData27700 : TypedTerm cData13748 cData4 :=
  (.mul cData27688 cData27683)

def cData27701 : TypedTerm cData13748 cData4 :=
  (.neg cData27700)

def cData27702 : TypedTerm cData13748 cData4 :=
  (.add cData27699 cData27701)

def cData27703 : TypedTerm cData13748 cData4 :=
  (.star cData27702)

def cData27704 : TypedTerm cData13748 cData4 :=
  (.mul cData27703 cData27184)

def cData27705 : TypedTerm cData13748 cData4 :=
  (.add cData27698 cData27704)

def cData27706 : TypedTerm cData13748 cData4 :=
  (.mul cData27678 cData27689)

def cData27707 : TypedTerm cData13748 cData4 :=
  (.mul cData27680 cData27691)

def cData27708 : TypedTerm cData13748 cData4 :=
  (.neg cData27707)

def cData27709 : TypedTerm cData13748 cData4 :=
  (.add cData27706 cData27708)

def cData27710 : TypedTerm cData13748 cData4 :=
  (.star cData27709)

def cData27711 : TypedTerm cData13748 cData4 :=
  (.mul cData27710 cData27180)

def cData27712 : TypedTerm cData13748 cData4 :=
  (.add cData27694 cData27695)

def cData27713 : TypedTerm cData13748 cData4 :=
  (.star cData27712)

def cData27714 : TypedTerm cData13748 cData4 :=
  (.mul cData27713 cData27184)

def cData27715 : TypedTerm cData13748 cData4 :=
  (.add cData27711 cData27714)

def cData27716 : TypedTerm cData13748 cData5 :=
  (.pair cData27705 cData27715)

def cData27717 : TypedTerm cData13748 cData4 :=
  (.app cData27676 cData27716)

def cData27718 : TypedTerm cData13741 cData6 :=
  (.lam cData27717)

def cData27719 : TypedFormula cData13741 :=
  (.eq cData27718 cData27669)

def cData27720 : TypedFormula cData13741 :=
  (.imp cData27719 cData27670)

def cProof372 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))))))

theorem cAccepted372 : checkTyped inferRule cData13741 cData27436 cData27720 cProof372 = true :=
  by decide +kernel

def cData27721 : TypedFormula cData13741 :=
  (.imp cData27719 cData27719)

def cProof373 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 2)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))) (.lam (.prod .scalar .scalar) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))))))

theorem cAccepted373 : checkTyped inferRule cData13741 cData27436 cData27721 cProof373 = true :=
  by decide +kernel

def cData27722 : TypedFormula cData13741 :=
  (.eq cData25980 cData25975)

def cProof374 : P :=
  (.hyp 0)

theorem cAccepted374 : checkTyped inferRule cData13741 cData27436 cData25981 cProof374 = true :=
  by decide +kernel

def cProof375 : P :=
  (.eqSymm cProof374)

theorem cAccepted375 : checkTyped inferRule cData13741 cData27436 cData27722 cProof375 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData13741 cData27436 cData25980 cData25975 cProof374 cAccepted374)

def cData27723 : TypedTerm cData26018 cData16 :=
  (.bound (.succ (.succ .zero)))

def cData27724 : List Ty :=
  [cData15, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27725 : TypedTerm cData27724 cData15 :=
  (.bound .zero)

def cData27726 : TypedTerm cData27724 cData4 :=
  (.fst cData27725)

def cData27727 : TypedTerm cData27724 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData27728 : TypedTerm cData27724 cData4 :=
  .one

def cData27729 : TypedTerm cData27724 cData5 :=
  (.bound (.succ .zero))

def cData27730 : TypedTerm cData27724 cData4 :=
  (.fst cData27729)

def cData27731 : TypedTerm cData27724 cData5 :=
  (.snd cData27725)

def cData27732 : TypedTerm cData27724 cData4 :=
  (.fst cData27731)

def cData27733 : TypedTerm cData27724 cData4 :=
  (.star cData27732)

def cData27734 : TypedTerm cData27724 cData4 :=
  (.mul cData27730 cData27733)

def cData27735 : TypedTerm cData27724 cData4 :=
  (.snd cData27729)

def cData27736 : TypedTerm cData27724 cData4 :=
  (.snd cData27731)

def cData27737 : TypedTerm cData27724 cData4 :=
  (.star cData27736)

def cData27738 : TypedTerm cData27724 cData4 :=
  (.mul cData27735 cData27737)

def cData27739 : TypedTerm cData27724 cData4 :=
  (.add cData27734 cData27738)

def cData27740 : TypedTerm cData27724 cData4 :=
  (.add cData27728 cData27739)

def cData27741 : TypedTerm cData27724 cData4 :=
  (.mul cData27740 cData27740)

def cData27742 : TypedTerm cData27724 cData4 :=
  (.mul cData27741 cData27740)

def cData27743 : TypedTerm cData27724 cData4 :=
  (.neg cData27739)

def cData27744 : TypedTerm cData27724 cData4 :=
  (.add cData27728 cData27743)

def cData27745 : TypedTerm cData27724 cData4 :=
  (.mul cData27744 cData27744)

def cData27746 : TypedTerm cData27724 cData4 :=
  (.mul cData27745 cData27744)

def cData27747 : TypedTerm cData27724 cData4 :=
  (.inv cData27746)

def cData27748 : TypedTerm cData27724 cData4 :=
  (.ite cData27727 cData27742 cData27747)

def cData27749 : TypedTerm cData27724 cData4 :=
  (.mul cData27726 cData27748)

def cData27750 : TypedTerm cData26018 cData4 :=
  (.sum cData27723 cData27749)

def cData27751 : TypedTerm cData13748 cData6 :=
  (.lam cData27750)

def cData27752 : TypedTerm cData13748 cData4 :=
  (.app cData27751 cData27716)

def cData27753 : TypedTerm cData13741 cData6 :=
  (.lam cData27752)

def cData27754 : TypedFormula cData13741 :=
  (.eq cData27753 cData27669)

def cData27755 : TypedFormula cData13748 :=
  (.eq cData27676 cData27751)

def cData27756 : TypedTerm cData13748 cData4 :=
  (.mul cData27683 cData27680)

def cData27757 : TypedTerm cData13748 cData4 :=
  (.mul cData27691 cData27688)

def cData27758 : TypedTerm cData13748 cData4 :=
  (.add cData27756 cData27757)

def cData27759 : TypedFormula cData13748 :=
  (.eq cData27758 cData27187)

def cData27760 : TypedTerm cData13748 cData4 :=
  (.mul cData27678 cData27688)

def cData27761 : TypedTerm cData13748 cData4 :=
  (.mul cData27687 cData27680)

def cData27762 : TypedTerm cData13748 cData4 :=
  (.neg cData27761)

def cData27763 : TypedTerm cData13748 cData4 :=
  (.add cData27760 cData27762)

def cData27764 : TypedTerm cData13748 cData4 :=
  (.fst cData27672)

def cData27765 : TypedFormula cData13748 :=
  (.eq cData27763 cData27764)

def cData27766 : TypedFormula cData13748 :=
  (.conj cData27759 cData27765)

def cData27767 : TypedTerm cData13748 cData7 :=
  (.fst cData27671)

def cData27768 : TypedTerm cData27198 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData27769 : TypedTerm cData27198 cData4 :=
  .one

def cData27770 : TypedTerm cData27198 cData4 :=
  (.star cData27244)

def cData27771 : TypedTerm cData27198 cData4 :=
  (.mul cData27224 cData27770)

def cData27772 : TypedTerm cData27198 cData4 :=
  (.star cData27246)

def cData27773 : TypedTerm cData27198 cData4 :=
  (.mul cData27230 cData27772)

def cData27774 : TypedTerm cData27198 cData4 :=
  (.add cData27771 cData27773)

def cData27775 : TypedTerm cData27198 cData4 :=
  (.add cData27769 cData27774)

def cData27776 : TypedTerm cData27198 cData4 :=
  (.mul cData27775 cData27775)

def cData27777 : TypedTerm cData27198 cData4 :=
  (.mul cData27776 cData27775)

def cData27778 : TypedTerm cData27198 cData4 :=
  (.neg cData27774)

def cData27779 : TypedTerm cData27198 cData4 :=
  (.add cData27769 cData27778)

def cData27780 : TypedTerm cData27198 cData4 :=
  (.mul cData27779 cData27779)

def cData27781 : TypedTerm cData27198 cData4 :=
  (.mul cData27780 cData27779)

def cData27782 : TypedTerm cData27198 cData4 :=
  (.inv cData27781)

def cData27783 : TypedTerm cData27198 cData4 :=
  (.ite cData27768 cData27777 cData27782)

def cData27784 : TypedTerm cData26018 cData6 :=
  (.lam cData27783)

def cData27785 : TypedTerm cData13748 cData7 :=
  (.lam cData27784)

def cData27786 : TypedFormula cData13748 :=
  (.eq cData27767 cData27785)

def cData27787 : TypedTerm cData13748 cData4 :=
  (.star cData27764)

def cData27788 : TypedTerm cData13748 cData4 :=
  (.mul cData27787 cData27764)

def cData27789 : TypedTerm cData13748 cData4 :=
  .one

def cData27790 : TypedFormula cData13748 :=
  (.eq cData27788 cData27789)

def cData27791 : TypedTerm cData13748 cData4 :=
  (.mul cData27683 cData27678)

def cData27792 : TypedTerm cData13748 cData4 :=
  (.mul cData27691 cData27687)

def cData27793 : TypedTerm cData13748 cData4 :=
  (.add cData27791 cData27792)

def cData27794 : TypedFormula cData13748 :=
  (.eq cData27793 cData27789)

def cData27795 : TypedFormula cData13748 :=
  (.conj cData27790 cData27794)

def cData27796 : TypedFormula cData13748 :=
  (.conj cData27786 cData27795)

def cData27797 : TypedTerm cData27295 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData27798 : TypedTerm cData27295 cData11 :=
  (.snd cData27797)

def cData27799 : TypedTerm cData27295 cData10 :=
  (.snd cData27798)

def cData27800 : TypedTerm cData27295 cData9 :=
  (.snd cData27799)

def cData27801 : TypedTerm cData27295 cData6 :=
  (.app cData27800 cData27300)

def cData27802 : TypedTerm cData27304 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData27803 : TypedTerm cData27304 cData4 :=
  (.ite cData27802 cData27322 cData27327)

def cData27804 : TypedTerm cData27304 cData4 :=
  (.mul cData27306 cData27803)

def cData27805 : TypedTerm cData27302 cData4 :=
  (.sum cData27303 cData27804)

def cData27806 : TypedTerm cData27295 cData6 :=
  (.lam cData27805)

def cData27807 : TypedFormula cData27295 :=
  (.eq cData27801 cData27806)

def cData27808 : TypedFormula cData27294 :=
  (.ex cData16 cData27807)

def cData27809 : TypedFormula cData13748 :=
  (.all cData8 cData27808)

def cData27810 : TypedFormula cData27295 :=
  (.eq cData27338 cData27331)

def cData27811 : TypedFormula cData27294 :=
  (.ex cData16 cData27810)

def cData27812 : TypedFormula cData13748 :=
  (.all cData8 cData27811)

def cData27813 : TypedTerm cData13748 cData7 :=
  (.fst cData27173)

def cData27814 : TypedTerm cData27198 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData27815 : TypedTerm cData27198 cData4 :=
  (.ite cData27814 cData27777 cData27782)

def cData27816 : TypedTerm cData26018 cData6 :=
  (.lam cData27815)

def cData27817 : TypedTerm cData13748 cData7 :=
  (.lam cData27816)

def cData27818 : TypedFormula cData13748 :=
  (.eq cData27813 cData27817)

def cData27819 : TypedTerm cData13748 cData4 :=
  (.star cData27193)

def cData27820 : TypedTerm cData13748 cData4 :=
  (.mul cData27819 cData27193)

def cData27821 : TypedFormula cData13748 :=
  (.eq cData27820 cData27789)

def cData27822 : TypedTerm cData13748 cData4 :=
  (.mul cData27178 cData27177)

def cData27823 : TypedTerm cData13748 cData4 :=
  (.mul cData27183 cData27182)

def cData27824 : TypedTerm cData13748 cData4 :=
  (.add cData27822 cData27823)

def cData27825 : TypedFormula cData13748 :=
  (.eq cData27824 cData27789)

def cData27826 : TypedFormula cData13748 :=
  (.conj cData27821 cData27825)

def cData27827 : TypedFormula cData13748 :=
  (.conj cData27818 cData27826)

def cData27828 : TypedTerm cData26018 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData27829 : TypedTerm cData26018 cData11 :=
  (.snd cData27828)

def cData27830 : TypedTerm cData26018 cData10 :=
  (.snd cData27829)

def cData27831 : TypedTerm cData26018 cData5 :=
  (.fst cData27830)

def cData27832 : TypedTerm cData26018 cData4 :=
  (.fst cData27831)

def cData27833 : TypedTerm cData26018 cData4 :=
  (.star cData27832)

def cData27834 : TypedTerm cData26018 cData4 :=
  (.mul cData27833 cData26064)

def cData27835 : TypedTerm cData26018 cData4 :=
  (.snd cData27831)

def cData27836 : TypedTerm cData26018 cData4 :=
  (.star cData27835)

def cData27837 : TypedTerm cData26018 cData4 :=
  (.mul cData27836 cData26066)

def cData27838 : TypedTerm cData26018 cData4 :=
  (.add cData27834 cData27837)

def cData27839 : TypedTerm cData26018 cData4 :=
  .zero

def cData27840 : TypedFormula cData26018 :=
  (.eq cData27838 cData27839)

def cData27841 : TypedTerm cData26018 cData4 :=
  (.mul cData27832 cData26066)

def cData27842 : TypedTerm cData26018 cData4 :=
  (.mul cData27835 cData26064)

def cData27843 : TypedTerm cData26018 cData4 :=
  (.neg cData27842)

def cData27844 : TypedTerm cData26018 cData4 :=
  (.add cData27841 cData27843)

def cData27845 : TypedTerm cData26018 cData4 :=
  (.fst cData27829)

def cData27846 : TypedFormula cData26018 :=
  (.eq cData27844 cData27845)

def cData27847 : TypedFormula cData26018 :=
  (.conj cData27840 cData27846)

def cData27848 : TypedTerm cData26018 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData27849 : TypedTerm cData26018 cData7 :=
  (.fst cData27848)

def cData27850 : List Ty :=
  [cData5, cData5, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27851 : TypedTerm cData27850 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData27852 : TypedTerm cData27850 cData7 :=
  (.fst cData27851)

def cData27853 : TypedTerm cData27850 cData11 :=
  (.snd cData27851)

def cData27854 : TypedTerm cData27850 cData10 :=
  (.snd cData27853)

def cData27855 : TypedTerm cData27850 cData5 :=
  (.fst cData27854)

def cData27856 : TypedTerm cData27850 cData4 :=
  (.fst cData27855)

def cData27857 : TypedTerm cData27850 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData27858 : TypedTerm cData27850 cData4 :=
  (.fst cData27857)

def cData27859 : TypedTerm cData27850 cData4 :=
  (.star cData27858)

def cData27860 : TypedTerm cData27850 cData4 :=
  (.mul cData27856 cData27859)

def cData27861 : TypedTerm cData27850 cData4 :=
  (.star cData27856)

def cData27862 : TypedTerm cData27850 cData4 :=
  (.mul cData27858 cData27861)

def cData27863 : TypedTerm cData27850 cData4 :=
  (.neg cData27862)

def cData27864 : TypedTerm cData27850 cData4 :=
  (.add cData27860 cData27863)

def cData27865 : TypedTerm cData27850 cData4 :=
  (.snd cData27855)

def cData27866 : TypedTerm cData27850 cData4 :=
  (.snd cData27857)

def cData27867 : TypedTerm cData27850 cData4 :=
  (.star cData27866)

def cData27868 : TypedTerm cData27850 cData4 :=
  (.mul cData27865 cData27867)

def cData27869 : TypedTerm cData27850 cData4 :=
  (.star cData27865)

def cData27870 : TypedTerm cData27850 cData4 :=
  (.mul cData27866 cData27869)

def cData27871 : TypedTerm cData27850 cData4 :=
  (.neg cData27870)

def cData27872 : TypedTerm cData27850 cData4 :=
  (.add cData27868 cData27871)

def cData27873 : TypedTerm cData27850 cData4 :=
  (.add cData27864 cData27872)

def cData27874 : TypedTerm cData27850 cData4 :=
  (.add cData27864 cData27873)

def cData27875 : TypedTerm cData27850 cData5 :=
  (.bound (.succ .zero))

def cData27876 : TypedTerm cData27850 cData4 :=
  (.fst cData27875)

def cData27877 : TypedTerm cData27850 cData4 :=
  (.mul cData27874 cData27876)

def cData27878 : TypedTerm cData27850 cData4 :=
  (.mul cData27856 cData27867)

def cData27879 : TypedTerm cData27850 cData4 :=
  (.mul cData27858 cData27869)

def cData27880 : TypedTerm cData27850 cData4 :=
  (.neg cData27879)

def cData27881 : TypedTerm cData27850 cData4 :=
  (.add cData27878 cData27880)

def cData27882 : TypedTerm cData27850 cData4 :=
  (.snd cData27875)

def cData27883 : TypedTerm cData27850 cData4 :=
  (.mul cData27881 cData27882)

def cData27884 : TypedTerm cData27850 cData4 :=
  (.add cData27877 cData27883)

def cData27885 : TypedTerm cData27850 cData4 :=
  (.mul cData27865 cData27859)

def cData27886 : TypedTerm cData27850 cData4 :=
  (.mul cData27866 cData27861)

def cData27887 : TypedTerm cData27850 cData4 :=
  (.neg cData27886)

def cData27888 : TypedTerm cData27850 cData4 :=
  (.add cData27885 cData27887)

def cData27889 : TypedTerm cData27850 cData4 :=
  (.mul cData27888 cData27876)

def cData27890 : TypedTerm cData27850 cData4 :=
  (.add cData27872 cData27873)

def cData27891 : TypedTerm cData27850 cData4 :=
  (.mul cData27890 cData27882)

def cData27892 : TypedTerm cData27850 cData4 :=
  (.add cData27889 cData27891)

def cData27893 : TypedTerm cData27850 cData5 :=
  (.pair cData27884 cData27892)

def cData27894 : TypedTerm cData27850 cData6 :=
  (.app cData27852 cData27893)

def cData27895 : TypedTerm cData27850 cData5 :=
  (.bound .zero)

def cData27896 : TypedTerm cData27850 cData4 :=
  (.fst cData27895)

def cData27897 : TypedTerm cData27850 cData4 :=
  (.mul cData27874 cData27896)

def cData27898 : TypedTerm cData27850 cData4 :=
  (.snd cData27895)

def cData27899 : TypedTerm cData27850 cData4 :=
  (.mul cData27881 cData27898)

def cData27900 : TypedTerm cData27850 cData4 :=
  (.add cData27897 cData27899)

def cData27901 : TypedTerm cData27850 cData4 :=
  (.mul cData27888 cData27896)

def cData27902 : TypedTerm cData27850 cData4 :=
  (.mul cData27890 cData27898)

def cData27903 : TypedTerm cData27850 cData4 :=
  (.add cData27901 cData27902)

def cData27904 : TypedTerm cData27850 cData5 :=
  (.pair cData27900 cData27903)

def cData27905 : TypedTerm cData27850 cData4 :=
  (.app cData27894 cData27904)

def cData27906 : TypedTerm cData27198 cData6 :=
  (.lam cData27905)

def cData27907 : TypedTerm cData26018 cData7 :=
  (.lam cData27906)

def cData27908 : TypedFormula cData26018 :=
  (.eq cData27849 cData27907)

def cData27909 : TypedTerm cData26018 cData12 :=
  (.snd cData27848)

def cData27910 : TypedTerm cData26018 cData7 :=
  (.fst cData27909)

def cData27911 : TypedFormula cData26018 :=
  (.eq cData27910 cData27849)

def cData27912 : TypedTerm cData26018 cData11 :=
  (.snd cData27909)

def cData27913 : TypedTerm cData26018 cData4 :=
  (.fst cData27912)

def cData27914 : TypedFormula cData26018 :=
  (.eq cData27913 cData27845)

def cData27915 : TypedTerm cData26018 cData10 :=
  (.snd cData27912)

def cData27916 : TypedTerm cData26018 cData5 :=
  (.fst cData27915)

def cData27917 : TypedTerm cData26018 cData4 :=
  (.mul cData27832 cData27071)

def cData27918 : TypedTerm cData26018 cData4 :=
  (.mul cData26064 cData27833)

def cData27919 : TypedTerm cData26018 cData4 :=
  (.neg cData27918)

def cData27920 : TypedTerm cData26018 cData4 :=
  (.add cData27917 cData27919)

def cData27921 : TypedTerm cData26018 cData4 :=
  (.mul cData27835 cData27073)

def cData27922 : TypedTerm cData26018 cData4 :=
  (.mul cData26066 cData27836)

def cData27923 : TypedTerm cData26018 cData4 :=
  (.neg cData27922)

def cData27924 : TypedTerm cData26018 cData4 :=
  (.add cData27921 cData27923)

def cData27925 : TypedTerm cData26018 cData4 :=
  (.add cData27920 cData27924)

def cData27926 : TypedTerm cData26018 cData4 :=
  (.add cData27920 cData27925)

def cData27927 : TypedTerm cData26018 cData4 :=
  (.mul cData27926 cData27832)

def cData27928 : TypedTerm cData26018 cData4 :=
  (.mul cData27832 cData27073)

def cData27929 : TypedTerm cData26018 cData4 :=
  (.mul cData26064 cData27836)

def cData27930 : TypedTerm cData26018 cData4 :=
  (.neg cData27929)

def cData27931 : TypedTerm cData26018 cData4 :=
  (.add cData27928 cData27930)

def cData27932 : TypedTerm cData26018 cData4 :=
  (.mul cData27931 cData27835)

def cData27933 : TypedTerm cData26018 cData4 :=
  (.add cData27927 cData27932)

def cData27934 : TypedTerm cData26018 cData4 :=
  (.mul cData27835 cData27071)

def cData27935 : TypedTerm cData26018 cData4 :=
  (.mul cData26066 cData27833)

def cData27936 : TypedTerm cData26018 cData4 :=
  (.neg cData27935)

def cData27937 : TypedTerm cData26018 cData4 :=
  (.add cData27934 cData27936)

def cData27938 : TypedTerm cData26018 cData4 :=
  (.mul cData27937 cData27832)

def cData27939 : TypedTerm cData26018 cData4 :=
  (.add cData27924 cData27925)

def cData27940 : TypedTerm cData26018 cData4 :=
  (.mul cData27939 cData27835)

def cData27941 : TypedTerm cData26018 cData4 :=
  (.add cData27938 cData27940)

def cData27942 : TypedTerm cData26018 cData5 :=
  (.pair cData27933 cData27941)

def cData27943 : TypedFormula cData26018 :=
  (.eq cData27916 cData27942)

def cData27944 : List Ty :=
  [cData8, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27945 : List Ty :=
  [cData16, cData8, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27946 : TypedTerm cData27945 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData27947 : TypedTerm cData27945 cData11 :=
  (.snd cData27946)

def cData27948 : TypedTerm cData27945 cData10 :=
  (.snd cData27947)

def cData27949 : TypedTerm cData27945 cData9 :=
  (.snd cData27948)

def cData27950 : TypedTerm cData27945 cData8 :=
  (.bound (.succ .zero))

def cData27951 : TypedTerm cData27945 cData6 :=
  (.app cData27949 cData27950)

def cData27952 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27953 : TypedTerm cData27952 cData16 :=
  (.bound (.succ .zero))

def cData27954 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData27955 : TypedTerm cData27954 cData15 :=
  (.bound .zero)

def cData27956 : TypedTerm cData27954 cData4 :=
  (.fst cData27955)

def cData27957 : TypedTerm cData27954 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData27958 : TypedTerm cData27954 cData4 :=
  .one

def cData27959 : TypedTerm cData27954 cData5 :=
  (.bound (.succ .zero))

def cData27960 : TypedTerm cData27954 cData4 :=
  (.fst cData27959)

def cData27961 : TypedTerm cData27954 cData5 :=
  (.snd cData27955)

def cData27962 : TypedTerm cData27954 cData4 :=
  (.fst cData27961)

def cData27963 : TypedTerm cData27954 cData4 :=
  (.star cData27962)

def cData27964 : TypedTerm cData27954 cData4 :=
  (.mul cData27960 cData27963)

def cData27965 : TypedTerm cData27954 cData4 :=
  (.snd cData27959)

def cData27966 : TypedTerm cData27954 cData4 :=
  (.snd cData27961)

def cData27967 : TypedTerm cData27954 cData4 :=
  (.star cData27966)

def cData27968 : TypedTerm cData27954 cData4 :=
  (.mul cData27965 cData27967)

def cData27969 : TypedTerm cData27954 cData4 :=
  (.add cData27964 cData27968)

def cData27970 : TypedTerm cData27954 cData4 :=
  (.add cData27958 cData27969)

def cData27971 : TypedTerm cData27954 cData4 :=
  (.mul cData27970 cData27970)

def cData27972 : TypedTerm cData27954 cData4 :=
  (.mul cData27971 cData27970)

def cData27973 : TypedTerm cData27954 cData4 :=
  (.neg cData27969)

def cData27974 : TypedTerm cData27954 cData4 :=
  (.add cData27958 cData27973)

def cData27975 : TypedTerm cData27954 cData4 :=
  (.mul cData27974 cData27974)

def cData27976 : TypedTerm cData27954 cData4 :=
  (.mul cData27975 cData27974)

def cData27977 : TypedTerm cData27954 cData4 :=
  (.inv cData27976)

def cData27978 : TypedTerm cData27954 cData4 :=
  (.ite cData27957 cData27972 cData27977)

def cData27979 : TypedTerm cData27954 cData4 :=
  (.mul cData27956 cData27978)

def cData27980 : TypedTerm cData27952 cData4 :=
  (.sum cData27953 cData27979)

def cData27981 : TypedTerm cData27945 cData6 :=
  (.lam cData27980)

def cData27982 : TypedFormula cData27945 :=
  (.eq cData27951 cData27981)

def cData27983 : TypedTerm cData27945 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData27984 : TypedTerm cData27945 cData12 :=
  (.snd cData27983)

def cData27985 : TypedTerm cData27945 cData11 :=
  (.snd cData27984)

def cData27986 : TypedTerm cData27945 cData10 :=
  (.snd cData27985)

def cData27987 : TypedTerm cData27945 cData9 :=
  (.snd cData27986)

def cData27988 : TypedTerm cData27945 cData6 :=
  (.app cData27987 cData27950)

def cData27989 : TypedTerm cData27954 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData27990 : TypedTerm cData27954 cData11 :=
  (.snd cData27989)

def cData27991 : TypedTerm cData27954 cData10 :=
  (.snd cData27990)

def cData27992 : TypedTerm cData27954 cData5 :=
  (.fst cData27991)

def cData27993 : TypedTerm cData27954 cData4 :=
  (.fst cData27992)

def cData27994 : TypedTerm cData27954 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData27995 : TypedTerm cData27954 cData4 :=
  (.fst cData27994)

def cData27996 : TypedTerm cData27954 cData4 :=
  (.star cData27995)

def cData27997 : TypedTerm cData27954 cData4 :=
  (.mul cData27993 cData27996)

def cData27998 : TypedTerm cData27954 cData4 :=
  (.star cData27993)

def cData27999 : TypedTerm cData27954 cData4 :=
  (.mul cData27995 cData27998)

def cData28000 : TypedTerm cData27954 cData4 :=
  (.neg cData27999)

def cData28001 : TypedTerm cData27954 cData4 :=
  (.add cData27997 cData28000)

def cData28002 : TypedTerm cData27954 cData4 :=
  (.snd cData27992)

def cData28003 : TypedTerm cData27954 cData4 :=
  (.snd cData27994)

def cData28004 : TypedTerm cData27954 cData4 :=
  (.star cData28003)

def cData28005 : TypedTerm cData27954 cData4 :=
  (.mul cData28002 cData28004)

def cData28006 : TypedTerm cData27954 cData4 :=
  (.star cData28002)

def cData28007 : TypedTerm cData27954 cData4 :=
  (.mul cData28003 cData28006)

def cData28008 : TypedTerm cData27954 cData4 :=
  (.neg cData28007)

def cData28009 : TypedTerm cData27954 cData4 :=
  (.add cData28005 cData28008)

def cData28010 : TypedTerm cData27954 cData4 :=
  (.add cData28001 cData28009)

def cData28011 : TypedTerm cData27954 cData4 :=
  (.add cData28001 cData28010)

def cData28012 : TypedTerm cData27954 cData4 :=
  (.mul cData28011 cData27962)

def cData28013 : TypedTerm cData27954 cData4 :=
  (.mul cData27993 cData28004)

def cData28014 : TypedTerm cData27954 cData4 :=
  (.mul cData27995 cData28006)

def cData28015 : TypedTerm cData27954 cData4 :=
  (.neg cData28014)

def cData28016 : TypedTerm cData27954 cData4 :=
  (.add cData28013 cData28015)

def cData28017 : TypedTerm cData27954 cData4 :=
  (.mul cData28016 cData27966)

def cData28018 : TypedTerm cData27954 cData4 :=
  (.add cData28012 cData28017)

def cData28019 : TypedTerm cData27954 cData4 :=
  (.mul cData28002 cData27996)

def cData28020 : TypedTerm cData27954 cData4 :=
  (.mul cData28003 cData27998)

def cData28021 : TypedTerm cData27954 cData4 :=
  (.neg cData28020)

def cData28022 : TypedTerm cData27954 cData4 :=
  (.add cData28019 cData28021)

def cData28023 : TypedTerm cData27954 cData4 :=
  (.mul cData28022 cData27962)

def cData28024 : TypedTerm cData27954 cData4 :=
  (.add cData28009 cData28010)

def cData28025 : TypedTerm cData27954 cData4 :=
  (.mul cData28024 cData27966)

def cData28026 : TypedTerm cData27954 cData4 :=
  (.add cData28023 cData28025)

def cData28027 : TypedTerm cData27954 cData5 :=
  (.pair cData28018 cData28026)

def cData28028 : TypedTerm cData27954 cData4 :=
  (.fst cData28027)

def cData28029 : TypedTerm cData27954 cData4 :=
  (.star cData28028)

def cData28030 : TypedTerm cData27954 cData4 :=
  (.mul cData27960 cData28029)

def cData28031 : TypedTerm cData27954 cData4 :=
  (.snd cData28027)

def cData28032 : TypedTerm cData27954 cData4 :=
  (.star cData28031)

def cData28033 : TypedTerm cData27954 cData4 :=
  (.mul cData27965 cData28032)

def cData28034 : TypedTerm cData27954 cData4 :=
  (.add cData28030 cData28033)

def cData28035 : TypedTerm cData27954 cData4 :=
  (.add cData27958 cData28034)

def cData28036 : TypedTerm cData27954 cData4 :=
  (.mul cData28035 cData28035)

def cData28037 : TypedTerm cData27954 cData4 :=
  (.mul cData28036 cData28035)

def cData28038 : TypedTerm cData27954 cData4 :=
  (.neg cData28034)

def cData28039 : TypedTerm cData27954 cData4 :=
  (.add cData27958 cData28038)

def cData28040 : TypedTerm cData27954 cData4 :=
  (.mul cData28039 cData28039)

def cData28041 : TypedTerm cData27954 cData4 :=
  (.mul cData28040 cData28039)

def cData28042 : TypedTerm cData27954 cData4 :=
  (.inv cData28041)

def cData28043 : TypedTerm cData27954 cData4 :=
  (.ite cData27957 cData28037 cData28042)

def cData28044 : TypedTerm cData27954 cData4 :=
  (.mul cData27956 cData28043)

def cData28045 : TypedTerm cData27952 cData4 :=
  (.sum cData27953 cData28044)

def cData28046 : TypedTerm cData27945 cData6 :=
  (.lam cData28045)

def cData28047 : TypedFormula cData27945 :=
  (.eq cData27988 cData28046)

def cData28048 : TypedFormula cData27945 :=
  (.imp cData27982 cData28047)

def cData28049 : TypedFormula cData27944 :=
  (.all cData16 cData28048)

def cData28050 : TypedFormula cData26018 :=
  (.all cData8 cData28049)

def cData28051 : TypedFormula cData26018 :=
  (.conj cData27943 cData28050)

def cData28052 : TypedFormula cData26018 :=
  (.conj cData27914 cData28051)

def cData28053 : TypedFormula cData26018 :=
  (.conj cData27911 cData28052)

def cData28054 : TypedFormula cData26018 :=
  (.conj cData27908 cData28053)

def cData28055 : TypedFormula cData26018 :=
  (.conj cData27847 cData28054)

def cData28056 : TypedFormula cData13748 :=
  (.ex cData5 cData28055)

def cData28057 : TypedFormula cData13748 :=
  (.conj cData27827 cData28056)

def cData28058 : TypedFormula cData13748 :=
  (.conj cData27812 cData28057)

def cData28059 : TypedTerm cData13748 cData4 :=
  (.fst cData27422)

def cData28060 : TypedTerm cData13748 cData4 :=
  (.mul cData27178 cData28059)

def cData28061 : TypedTerm cData13748 cData4 :=
  (.snd cData27422)

def cData28062 : TypedTerm cData13748 cData4 :=
  (.mul cData27183 cData28061)

def cData28063 : TypedTerm cData13748 cData4 :=
  (.add cData28060 cData28062)

def cData28064 : TypedFormula cData13748 :=
  (.eq cData28063 cData27187)

def cData28065 : TypedTerm cData13748 cData4 :=
  (.mul cData27177 cData28061)

def cData28066 : TypedTerm cData13748 cData4 :=
  (.mul cData27182 cData28059)

def cData28067 : TypedTerm cData13748 cData4 :=
  (.neg cData28066)

def cData28068 : TypedTerm cData13748 cData4 :=
  (.add cData28065 cData28067)

def cData28069 : TypedFormula cData13748 :=
  (.eq cData28068 cData27193)

def cData28070 : TypedFormula cData13748 :=
  (.conj cData28064 cData28069)

def cData28071 : TypedTerm cData26018 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28072 : TypedFormula cData26018 :=
  (.eq cData26063 cData28071)

def cData28073 : TypedFormula cData26018 :=
  (.imp cData27847 cData28072)

def cData28074 : TypedFormula cData13748 :=
  (.all cData5 cData28073)

def cData28075 : TypedFormula cData13748 :=
  (.conj cData28070 cData28074)

def cData28076 : TypedFormula cData27294 :=
  (.ex cData16 cData27332)

def cData28077 : TypedFormula cData13748 :=
  (.all cData8 cData28076)

def cData28078 : TypedFormula cData13748 :=
  (.conj cData28077 cData27827)

def cData28079 : List (TypedFormula cData13748) :=
  [cData27755, cData27766, cData27796, cData27809, cData28058, cData28075, cData28078]

def cData28080 : TypedTerm cData27198 cData16 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28081 : List Ty :=
  [cData15, cData5, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28082 : TypedTerm cData28081 cData15 :=
  (.bound .zero)

def cData28083 : TypedTerm cData28081 cData4 :=
  (.fst cData28082)

def cData28084 : TypedTerm cData28081 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28085 : TypedTerm cData28081 cData4 :=
  .one

def cData28086 : TypedTerm cData28081 cData5 :=
  (.bound (.succ .zero))

def cData28087 : TypedTerm cData28081 cData4 :=
  (.fst cData28086)

def cData28088 : TypedTerm cData28081 cData5 :=
  (.snd cData28082)

def cData28089 : TypedTerm cData28081 cData4 :=
  (.fst cData28088)

def cData28090 : TypedTerm cData28081 cData4 :=
  (.star cData28089)

def cData28091 : TypedTerm cData28081 cData4 :=
  (.mul cData28087 cData28090)

def cData28092 : TypedTerm cData28081 cData4 :=
  (.snd cData28086)

def cData28093 : TypedTerm cData28081 cData4 :=
  (.snd cData28088)

def cData28094 : TypedTerm cData28081 cData4 :=
  (.star cData28093)

def cData28095 : TypedTerm cData28081 cData4 :=
  (.mul cData28092 cData28094)

def cData28096 : TypedTerm cData28081 cData4 :=
  (.add cData28091 cData28095)

def cData28097 : TypedTerm cData28081 cData4 :=
  (.add cData28085 cData28096)

def cData28098 : TypedTerm cData28081 cData4 :=
  (.mul cData28097 cData28097)

def cData28099 : TypedTerm cData28081 cData4 :=
  (.mul cData28098 cData28097)

def cData28100 : TypedTerm cData28081 cData4 :=
  (.neg cData28096)

def cData28101 : TypedTerm cData28081 cData4 :=
  (.add cData28085 cData28100)

def cData28102 : TypedTerm cData28081 cData4 :=
  (.mul cData28101 cData28101)

def cData28103 : TypedTerm cData28081 cData4 :=
  (.mul cData28102 cData28101)

def cData28104 : TypedTerm cData28081 cData4 :=
  (.inv cData28103)

def cData28105 : TypedTerm cData28081 cData4 :=
  (.ite cData28084 cData28099 cData28104)

def cData28106 : TypedTerm cData28081 cData4 :=
  (.mul cData28083 cData28105)

def cData28107 : TypedTerm cData27198 cData4 :=
  (.sum cData28080 cData28106)

def cData28108 : TypedTerm cData26018 cData6 :=
  (.lam cData28107)

def cData28109 : TypedTerm cData26018 cData4 :=
  (.star cData26042)

def cData28110 : TypedTerm cData26018 cData4 :=
  (.mul cData28109 cData26064)

def cData28111 : TypedTerm cData26018 cData4 :=
  (.star cData26056)

def cData28112 : TypedTerm cData26018 cData4 :=
  (.mul cData28111 cData26066)

def cData28113 : TypedTerm cData26018 cData4 :=
  (.add cData28110 cData28112)

def cData28114 : TypedTerm cData26018 cData4 :=
  (.star cData26049)

def cData28115 : TypedTerm cData26018 cData4 :=
  (.mul cData28114 cData26064)

def cData28116 : TypedTerm cData26018 cData4 :=
  (.star cData26058)

def cData28117 : TypedTerm cData26018 cData4 :=
  (.mul cData28116 cData26066)

def cData28118 : TypedTerm cData26018 cData4 :=
  (.add cData28115 cData28117)

def cData28119 : TypedTerm cData26018 cData5 :=
  (.pair cData28113 cData28118)

def cData28120 : TypedTerm cData26018 cData4 :=
  (.app cData28108 cData28119)

def cData28121 : TypedTerm cData13748 cData6 :=
  (.lam cData28120)

def cData28122 : TypedTerm cData13748 cData4 :=
  (.app cData28121 cData27179)

def cData28123 : TypedTerm cData27724 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData28124 : TypedTerm cData27724 cData11 :=
  (.snd cData28123)

def cData28125 : TypedTerm cData27724 cData10 :=
  (.snd cData28124)

def cData28126 : TypedTerm cData27724 cData5 :=
  (.fst cData28125)

def cData28127 : TypedTerm cData27724 cData4 :=
  (.fst cData28126)

def cData28128 : TypedTerm cData27724 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData28129 : TypedTerm cData27724 cData4 :=
  (.fst cData28128)

def cData28130 : TypedTerm cData27724 cData4 :=
  (.star cData28129)

def cData28131 : TypedTerm cData27724 cData4 :=
  (.mul cData28127 cData28130)

def cData28132 : TypedTerm cData27724 cData4 :=
  (.star cData28127)

def cData28133 : TypedTerm cData27724 cData4 :=
  (.mul cData28129 cData28132)

def cData28134 : TypedTerm cData27724 cData4 :=
  (.neg cData28133)

def cData28135 : TypedTerm cData27724 cData4 :=
  (.add cData28131 cData28134)

def cData28136 : TypedTerm cData27724 cData4 :=
  (.snd cData28126)

def cData28137 : TypedTerm cData27724 cData4 :=
  (.snd cData28128)

def cData28138 : TypedTerm cData27724 cData4 :=
  (.star cData28137)

def cData28139 : TypedTerm cData27724 cData4 :=
  (.mul cData28136 cData28138)

def cData28140 : TypedTerm cData27724 cData4 :=
  (.star cData28136)

def cData28141 : TypedTerm cData27724 cData4 :=
  (.mul cData28137 cData28140)

def cData28142 : TypedTerm cData27724 cData4 :=
  (.neg cData28141)

def cData28143 : TypedTerm cData27724 cData4 :=
  (.add cData28139 cData28142)

def cData28144 : TypedTerm cData27724 cData4 :=
  (.add cData28135 cData28143)

def cData28145 : TypedTerm cData27724 cData4 :=
  (.add cData28135 cData28144)

def cData28146 : TypedTerm cData27724 cData4 :=
  (.mul cData28145 cData27732)

def cData28147 : TypedTerm cData27724 cData4 :=
  (.mul cData28127 cData28138)

def cData28148 : TypedTerm cData27724 cData4 :=
  (.mul cData28129 cData28140)

def cData28149 : TypedTerm cData27724 cData4 :=
  (.neg cData28148)

def cData28150 : TypedTerm cData27724 cData4 :=
  (.add cData28147 cData28149)

def cData28151 : TypedTerm cData27724 cData4 :=
  (.mul cData28150 cData27736)

def cData28152 : TypedTerm cData27724 cData4 :=
  (.add cData28146 cData28151)

def cData28153 : TypedTerm cData27724 cData4 :=
  (.mul cData28136 cData28130)

def cData28154 : TypedTerm cData27724 cData4 :=
  (.mul cData28137 cData28132)

def cData28155 : TypedTerm cData27724 cData4 :=
  (.neg cData28154)

def cData28156 : TypedTerm cData27724 cData4 :=
  (.add cData28153 cData28155)

def cData28157 : TypedTerm cData27724 cData4 :=
  (.mul cData28156 cData27732)

def cData28158 : TypedTerm cData27724 cData4 :=
  (.add cData28143 cData28144)

def cData28159 : TypedTerm cData27724 cData4 :=
  (.mul cData28158 cData27736)

def cData28160 : TypedTerm cData27724 cData4 :=
  (.add cData28157 cData28159)

def cData28161 : TypedTerm cData27724 cData5 :=
  (.pair cData28152 cData28160)

def cData28162 : TypedTerm cData27724 cData15 :=
  (.pair cData27726 cData28161)

def cData28163 : TypedTerm cData26018 cData16 :=
  (.map cData27723 cData28162)

def cData28164 : TypedTerm cData26018 cData4 :=
  (.sum cData28163 cData27749)

def cData28165 : TypedTerm cData13748 cData6 :=
  (.lam cData28164)

def cData28166 : TypedTerm cData13748 cData4 :=
  (.app cData28165 cData27179)

def cData28167 : TypedFormula cData13748 :=
  (.eq cData28122 cData28166)

def cData28168 : TypedTerm cData13750 cData4 :=
  (.star cData27649)

def cData28169 : TypedTerm cData13750 cData4 :=
  (.mul cData28168 cData13756)

def cData28170 : TypedTerm cData13750 cData4 :=
  (.star cData27660)

def cData28171 : TypedTerm cData13750 cData4 :=
  (.mul cData28170 cData13761)

def cData28172 : TypedTerm cData13750 cData4 :=
  (.add cData28169 cData28171)

def cData28173 : TypedTerm cData13750 cData4 :=
  (.mul cData28172 cData13759)

def cData28174 : TypedTerm cData13750 cData4 :=
  (.star cData27654)

def cData28175 : TypedTerm cData13750 cData4 :=
  (.mul cData28174 cData13756)

def cData28176 : TypedTerm cData13750 cData4 :=
  (.star cData27662)

def cData28177 : TypedTerm cData13750 cData4 :=
  (.mul cData28176 cData13761)

def cData28178 : TypedTerm cData13750 cData4 :=
  (.add cData28175 cData28177)

def cData28179 : TypedTerm cData13750 cData4 :=
  (.mul cData28178 cData13763)

def cData28180 : TypedTerm cData13750 cData4 :=
  (.add cData28173 cData28179)

def cData28181 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData28180)

def cData28182 : TypedTerm cData13750 cData4 :=
  (.mul cData28181 cData28181)

def cData28183 : TypedTerm cData13750 cData4 :=
  (.mul cData28182 cData28181)

def cData28184 : TypedTerm cData13750 cData4 :=
  (.neg cData28180)

def cData28185 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData28184)

def cData28186 : TypedTerm cData13750 cData4 :=
  (.mul cData28185 cData28185)

def cData28187 : TypedTerm cData13750 cData4 :=
  (.mul cData28186 cData28185)

def cData28188 : TypedTerm cData13750 cData4 :=
  (.inv cData28187)

def cData28189 : TypedTerm cData13750 cData4 :=
  (.ite cData25976 cData28183 cData28188)

def cData28190 : TypedTerm cData13750 cData4 :=
  (.mul cData13752 cData28189)

def cData28191 : TypedTerm cData13748 cData4 :=
  (.sum cData13749 cData28190)

def cData28192 : TypedFormula cData13748 :=
  (.eq cData28191 cData27668)

def cData28193 : TypedFormula cData13748 :=
  (.imp cData28192 cData28167)

def cProof376 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.app (.lam (.prod .scalar .scalar) (.app (.lam (.prod .scalar .scalar) (.sum (.bound 3) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0))))))) (.bound 0)) (.app (.lam (.prod .scalar .scalar) (.sum (.map (.bound 2) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))) (.bound 0))))))))

theorem cAccepted376 : checkTyped inferRule cData13748 cData28079 cData28193 cProof376 = true :=
  by decide +kernel

def cData28194 : TypedTerm cData13750 cData5 :=
  (.pair cData28172 cData28178)

def cData28195 : TypedTerm cData13750 cData4 :=
  (.fst cData28194)

def cData28196 : TypedTerm cData13750 cData4 :=
  (.mul cData28195 cData13759)

def cData28197 : TypedTerm cData13750 cData4 :=
  (.snd cData28194)

def cData28198 : TypedTerm cData13750 cData4 :=
  (.mul cData28197 cData13763)

def cData28199 : TypedTerm cData13750 cData4 :=
  (.add cData28196 cData28198)

def cData28200 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData28199)

def cData28201 : TypedTerm cData13750 cData4 :=
  (.mul cData28200 cData28200)

def cData28202 : TypedTerm cData13750 cData4 :=
  (.mul cData28201 cData28200)

def cData28203 : TypedTerm cData13750 cData4 :=
  (.neg cData28199)

def cData28204 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData28203)

def cData28205 : TypedTerm cData13750 cData4 :=
  (.mul cData28204 cData28204)

def cData28206 : TypedTerm cData13750 cData4 :=
  (.mul cData28205 cData28204)

def cData28207 : TypedTerm cData13750 cData4 :=
  (.inv cData28206)

def cData28208 : TypedTerm cData13750 cData4 :=
  (.ite cData25976 cData28202 cData28207)

def cData28209 : TypedTerm cData13750 cData4 :=
  (.mul cData13752 cData28208)

def cData28210 : TypedTerm cData13748 cData4 :=
  (.sum cData13749 cData28209)

def cData28211 : TypedFormula cData13748 :=
  (.eq cData28210 cData27668)

def cData28212 : TypedFormula cData13748 :=
  (.imp cData28211 cData28192)

def cProof377 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0))))))))))))) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))))))

theorem cAccepted377 : checkTyped inferRule cData13748 cData28079 cData28212 cProof377 = true :=
  by decide +kernel

def cData28213 : TypedFormula cData13748 :=
  (.eq cData27668 cData28210)

def cData28214 : List Ty :=
  [cData16, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28215 : TypedTerm cData28214 cData16 :=
  (.bound .zero)

def cData28216 : List Ty :=
  [cData15, cData16, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28217 : TypedTerm cData28216 cData15 :=
  (.bound .zero)

def cData28218 : TypedTerm cData28216 cData4 :=
  (.fst cData28217)

def cData28219 : TypedTerm cData28216 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData28220 : TypedTerm cData28216 cData11 :=
  (.snd cData28219)

def cData28221 : TypedTerm cData28216 cData10 :=
  (.snd cData28220)

def cData28222 : TypedTerm cData28216 cData5 :=
  (.fst cData28221)

def cData28223 : TypedTerm cData28216 cData4 :=
  (.fst cData28222)

def cData28224 : TypedTerm cData28216 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData28225 : TypedTerm cData28216 cData4 :=
  (.fst cData28224)

def cData28226 : TypedTerm cData28216 cData4 :=
  (.star cData28225)

def cData28227 : TypedTerm cData28216 cData4 :=
  (.mul cData28223 cData28226)

def cData28228 : TypedTerm cData28216 cData4 :=
  (.star cData28223)

def cData28229 : TypedTerm cData28216 cData4 :=
  (.mul cData28225 cData28228)

def cData28230 : TypedTerm cData28216 cData4 :=
  (.neg cData28229)

def cData28231 : TypedTerm cData28216 cData4 :=
  (.add cData28227 cData28230)

def cData28232 : TypedTerm cData28216 cData4 :=
  (.snd cData28222)

def cData28233 : TypedTerm cData28216 cData4 :=
  (.snd cData28224)

def cData28234 : TypedTerm cData28216 cData4 :=
  (.star cData28233)

def cData28235 : TypedTerm cData28216 cData4 :=
  (.mul cData28232 cData28234)

def cData28236 : TypedTerm cData28216 cData4 :=
  (.star cData28232)

def cData28237 : TypedTerm cData28216 cData4 :=
  (.mul cData28233 cData28236)

def cData28238 : TypedTerm cData28216 cData4 :=
  (.neg cData28237)

def cData28239 : TypedTerm cData28216 cData4 :=
  (.add cData28235 cData28238)

def cData28240 : TypedTerm cData28216 cData4 :=
  (.add cData28231 cData28239)

def cData28241 : TypedTerm cData28216 cData4 :=
  (.add cData28231 cData28240)

def cData28242 : TypedTerm cData28216 cData5 :=
  (.snd cData28217)

def cData28243 : TypedTerm cData28216 cData4 :=
  (.fst cData28242)

def cData28244 : TypedTerm cData28216 cData4 :=
  (.mul cData28241 cData28243)

def cData28245 : TypedTerm cData28216 cData4 :=
  (.mul cData28223 cData28234)

def cData28246 : TypedTerm cData28216 cData4 :=
  (.mul cData28225 cData28236)

def cData28247 : TypedTerm cData28216 cData4 :=
  (.neg cData28246)

def cData28248 : TypedTerm cData28216 cData4 :=
  (.add cData28245 cData28247)

def cData28249 : TypedTerm cData28216 cData4 :=
  (.snd cData28242)

def cData28250 : TypedTerm cData28216 cData4 :=
  (.mul cData28248 cData28249)

def cData28251 : TypedTerm cData28216 cData4 :=
  (.add cData28244 cData28250)

def cData28252 : TypedTerm cData28216 cData4 :=
  (.mul cData28232 cData28226)

def cData28253 : TypedTerm cData28216 cData4 :=
  (.mul cData28233 cData28228)

def cData28254 : TypedTerm cData28216 cData4 :=
  (.neg cData28253)

def cData28255 : TypedTerm cData28216 cData4 :=
  (.add cData28252 cData28254)

def cData28256 : TypedTerm cData28216 cData4 :=
  (.mul cData28255 cData28243)

def cData28257 : TypedTerm cData28216 cData4 :=
  (.add cData28239 cData28240)

def cData28258 : TypedTerm cData28216 cData4 :=
  (.mul cData28257 cData28249)

def cData28259 : TypedTerm cData28216 cData4 :=
  (.add cData28256 cData28258)

def cData28260 : TypedTerm cData28216 cData5 :=
  (.pair cData28251 cData28259)

def cData28261 : TypedTerm cData28216 cData15 :=
  (.pair cData28218 cData28260)

def cData28262 : TypedTerm cData28214 cData16 :=
  (.map cData28215 cData28261)

def cData28263 : TypedTerm cData28216 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData28264 : TypedTerm cData28216 cData4 :=
  .one

def cData28265 : TypedTerm cData28216 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28266 : TypedTerm cData28216 cData4 :=
  (.fst cData28265)

def cData28267 : TypedTerm cData28216 cData4 :=
  (.star cData28243)

def cData28268 : TypedTerm cData28216 cData4 :=
  (.mul cData28266 cData28267)

def cData28269 : TypedTerm cData28216 cData4 :=
  (.snd cData28265)

def cData28270 : TypedTerm cData28216 cData4 :=
  (.star cData28249)

def cData28271 : TypedTerm cData28216 cData4 :=
  (.mul cData28269 cData28270)

def cData28272 : TypedTerm cData28216 cData4 :=
  (.add cData28268 cData28271)

def cData28273 : TypedTerm cData28216 cData4 :=
  (.add cData28264 cData28272)

def cData28274 : TypedTerm cData28216 cData4 :=
  (.mul cData28273 cData28273)

def cData28275 : TypedTerm cData28216 cData4 :=
  (.mul cData28274 cData28273)

def cData28276 : TypedTerm cData28216 cData4 :=
  (.neg cData28272)

def cData28277 : TypedTerm cData28216 cData4 :=
  (.add cData28264 cData28276)

def cData28278 : TypedTerm cData28216 cData4 :=
  (.mul cData28277 cData28277)

def cData28279 : TypedTerm cData28216 cData4 :=
  (.mul cData28278 cData28277)

def cData28280 : TypedTerm cData28216 cData4 :=
  (.inv cData28279)

def cData28281 : TypedTerm cData28216 cData4 :=
  (.ite cData28263 cData28275 cData28280)

def cData28282 : TypedTerm cData28216 cData4 :=
  (.mul cData28218 cData28281)

def cData28283 : TypedTerm cData28214 cData4 :=
  (.sum cData28262 cData28282)

def cData28284 : TypedTerm cData28216 cData4 :=
  (.star cData28241)

def cData28285 : TypedTerm cData28216 cData4 :=
  (.mul cData28284 cData28266)

def cData28286 : TypedTerm cData28216 cData4 :=
  (.star cData28255)

def cData28287 : TypedTerm cData28216 cData4 :=
  (.mul cData28286 cData28269)

def cData28288 : TypedTerm cData28216 cData4 :=
  (.add cData28285 cData28287)

def cData28289 : TypedTerm cData28216 cData4 :=
  (.star cData28248)

def cData28290 : TypedTerm cData28216 cData4 :=
  (.mul cData28289 cData28266)

def cData28291 : TypedTerm cData28216 cData4 :=
  (.star cData28257)

def cData28292 : TypedTerm cData28216 cData4 :=
  (.mul cData28291 cData28269)

def cData28293 : TypedTerm cData28216 cData4 :=
  (.add cData28290 cData28292)

def cData28294 : TypedTerm cData28216 cData5 :=
  (.pair cData28288 cData28293)

def cData28295 : TypedTerm cData28216 cData4 :=
  (.fst cData28294)

def cData28296 : TypedTerm cData28216 cData4 :=
  (.mul cData28295 cData28267)

def cData28297 : TypedTerm cData28216 cData4 :=
  (.snd cData28294)

def cData28298 : TypedTerm cData28216 cData4 :=
  (.mul cData28297 cData28270)

def cData28299 : TypedTerm cData28216 cData4 :=
  (.add cData28296 cData28298)

def cData28300 : TypedTerm cData28216 cData4 :=
  (.add cData28264 cData28299)

def cData28301 : TypedTerm cData28216 cData4 :=
  (.mul cData28300 cData28300)

def cData28302 : TypedTerm cData28216 cData4 :=
  (.mul cData28301 cData28300)

def cData28303 : TypedTerm cData28216 cData4 :=
  (.neg cData28299)

def cData28304 : TypedTerm cData28216 cData4 :=
  (.add cData28264 cData28303)

def cData28305 : TypedTerm cData28216 cData4 :=
  (.mul cData28304 cData28304)

def cData28306 : TypedTerm cData28216 cData4 :=
  (.mul cData28305 cData28304)

def cData28307 : TypedTerm cData28216 cData4 :=
  (.inv cData28306)

def cData28308 : TypedTerm cData28216 cData4 :=
  (.ite cData28263 cData28302 cData28307)

def cData28309 : TypedTerm cData28216 cData4 :=
  (.mul cData28218 cData28308)

def cData28310 : TypedTerm cData28214 cData4 :=
  (.sum cData28215 cData28309)

def cData28311 : TypedFormula cData28214 :=
  (.eq cData28283 cData28310)

def cData28312 : TypedFormula cData13748 :=
  (.all cData16 cData28311)

def cData28313 : List Ty :=
  [cData16, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28314 : TypedTerm cData28313 cData16 :=
  (.bound .zero)

def cData28315 : List Ty :=
  [cData15, cData16, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28316 : TypedTerm cData28315 cData15 :=
  (.bound .zero)

def cData28317 : TypedTerm cData28315 cData4 :=
  (.fst cData28316)

def cData28318 : TypedTerm cData28315 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData28319 : TypedTerm cData28315 cData11 :=
  (.snd cData28318)

def cData28320 : TypedTerm cData28315 cData10 :=
  (.snd cData28319)

def cData28321 : TypedTerm cData28315 cData5 :=
  (.fst cData28320)

def cData28322 : TypedTerm cData28315 cData4 :=
  (.fst cData28321)

def cData28323 : TypedTerm cData28315 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData28324 : TypedTerm cData28315 cData4 :=
  (.fst cData28323)

def cData28325 : TypedTerm cData28315 cData4 :=
  (.star cData28324)

def cData28326 : TypedTerm cData28315 cData4 :=
  (.mul cData28322 cData28325)

def cData28327 : TypedTerm cData28315 cData4 :=
  (.star cData28322)

def cData28328 : TypedTerm cData28315 cData4 :=
  (.mul cData28324 cData28327)

def cData28329 : TypedTerm cData28315 cData4 :=
  (.neg cData28328)

def cData28330 : TypedTerm cData28315 cData4 :=
  (.add cData28326 cData28329)

def cData28331 : TypedTerm cData28315 cData4 :=
  (.snd cData28321)

def cData28332 : TypedTerm cData28315 cData4 :=
  (.snd cData28323)

def cData28333 : TypedTerm cData28315 cData4 :=
  (.star cData28332)

def cData28334 : TypedTerm cData28315 cData4 :=
  (.mul cData28331 cData28333)

def cData28335 : TypedTerm cData28315 cData4 :=
  (.star cData28331)

def cData28336 : TypedTerm cData28315 cData4 :=
  (.mul cData28332 cData28335)

def cData28337 : TypedTerm cData28315 cData4 :=
  (.neg cData28336)

def cData28338 : TypedTerm cData28315 cData4 :=
  (.add cData28334 cData28337)

def cData28339 : TypedTerm cData28315 cData4 :=
  (.add cData28330 cData28338)

def cData28340 : TypedTerm cData28315 cData4 :=
  (.add cData28330 cData28339)

def cData28341 : TypedTerm cData28315 cData5 :=
  (.snd cData28316)

def cData28342 : TypedTerm cData28315 cData4 :=
  (.fst cData28341)

def cData28343 : TypedTerm cData28315 cData4 :=
  (.mul cData28340 cData28342)

def cData28344 : TypedTerm cData28315 cData4 :=
  (.mul cData28322 cData28333)

def cData28345 : TypedTerm cData28315 cData4 :=
  (.mul cData28324 cData28335)

def cData28346 : TypedTerm cData28315 cData4 :=
  (.neg cData28345)

def cData28347 : TypedTerm cData28315 cData4 :=
  (.add cData28344 cData28346)

def cData28348 : TypedTerm cData28315 cData4 :=
  (.snd cData28341)

def cData28349 : TypedTerm cData28315 cData4 :=
  (.mul cData28347 cData28348)

def cData28350 : TypedTerm cData28315 cData4 :=
  (.add cData28343 cData28349)

def cData28351 : TypedTerm cData28315 cData4 :=
  (.mul cData28331 cData28325)

def cData28352 : TypedTerm cData28315 cData4 :=
  (.mul cData28332 cData28327)

def cData28353 : TypedTerm cData28315 cData4 :=
  (.neg cData28352)

def cData28354 : TypedTerm cData28315 cData4 :=
  (.add cData28351 cData28353)

def cData28355 : TypedTerm cData28315 cData4 :=
  (.mul cData28354 cData28342)

def cData28356 : TypedTerm cData28315 cData4 :=
  (.add cData28338 cData28339)

def cData28357 : TypedTerm cData28315 cData4 :=
  (.mul cData28356 cData28348)

def cData28358 : TypedTerm cData28315 cData4 :=
  (.add cData28355 cData28357)

def cData28359 : TypedTerm cData28315 cData5 :=
  (.pair cData28350 cData28358)

def cData28360 : TypedTerm cData28315 cData15 :=
  (.pair cData28317 cData28359)

def cData28361 : TypedTerm cData28313 cData16 :=
  (.map cData28314 cData28360)

def cData28362 : TypedTerm cData28315 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28363 : TypedTerm cData28315 cData4 :=
  .one

def cData28364 : TypedTerm cData28315 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28365 : TypedTerm cData28315 cData4 :=
  (.fst cData28364)

def cData28366 : TypedTerm cData28315 cData4 :=
  (.star cData28342)

def cData28367 : TypedTerm cData28315 cData4 :=
  (.mul cData28365 cData28366)

def cData28368 : TypedTerm cData28315 cData4 :=
  (.snd cData28364)

def cData28369 : TypedTerm cData28315 cData4 :=
  (.star cData28348)

def cData28370 : TypedTerm cData28315 cData4 :=
  (.mul cData28368 cData28369)

def cData28371 : TypedTerm cData28315 cData4 :=
  (.add cData28367 cData28370)

def cData28372 : TypedTerm cData28315 cData4 :=
  (.add cData28363 cData28371)

def cData28373 : TypedTerm cData28315 cData4 :=
  (.mul cData28372 cData28372)

def cData28374 : TypedTerm cData28315 cData4 :=
  (.mul cData28373 cData28372)

def cData28375 : TypedTerm cData28315 cData4 :=
  (.neg cData28371)

def cData28376 : TypedTerm cData28315 cData4 :=
  (.add cData28363 cData28375)

def cData28377 : TypedTerm cData28315 cData4 :=
  (.mul cData28376 cData28376)

def cData28378 : TypedTerm cData28315 cData4 :=
  (.mul cData28377 cData28376)

def cData28379 : TypedTerm cData28315 cData4 :=
  (.inv cData28378)

def cData28380 : TypedTerm cData28315 cData4 :=
  (.ite cData28362 cData28374 cData28379)

def cData28381 : TypedTerm cData28315 cData4 :=
  (.mul cData28317 cData28380)

def cData28382 : TypedTerm cData28313 cData4 :=
  (.sum cData28361 cData28381)

def cData28383 : TypedTerm cData28315 cData4 :=
  (.star cData28340)

def cData28384 : TypedTerm cData28315 cData4 :=
  (.mul cData28383 cData28365)

def cData28385 : TypedTerm cData28315 cData4 :=
  (.star cData28354)

def cData28386 : TypedTerm cData28315 cData4 :=
  (.mul cData28385 cData28368)

def cData28387 : TypedTerm cData28315 cData4 :=
  (.add cData28384 cData28386)

def cData28388 : TypedTerm cData28315 cData4 :=
  (.star cData28347)

def cData28389 : TypedTerm cData28315 cData4 :=
  (.mul cData28388 cData28365)

def cData28390 : TypedTerm cData28315 cData4 :=
  (.star cData28356)

def cData28391 : TypedTerm cData28315 cData4 :=
  (.mul cData28390 cData28368)

def cData28392 : TypedTerm cData28315 cData4 :=
  (.add cData28389 cData28391)

def cData28393 : TypedTerm cData28315 cData5 :=
  (.pair cData28387 cData28392)

def cData28394 : TypedTerm cData28315 cData4 :=
  (.fst cData28393)

def cData28395 : TypedTerm cData28315 cData4 :=
  (.mul cData28394 cData28366)

def cData28396 : TypedTerm cData28315 cData4 :=
  (.snd cData28393)

def cData28397 : TypedTerm cData28315 cData4 :=
  (.mul cData28396 cData28369)

def cData28398 : TypedTerm cData28315 cData4 :=
  (.add cData28395 cData28397)

def cData28399 : TypedTerm cData28315 cData4 :=
  (.add cData28363 cData28398)

def cData28400 : TypedTerm cData28315 cData4 :=
  (.mul cData28399 cData28399)

def cData28401 : TypedTerm cData28315 cData4 :=
  (.mul cData28400 cData28399)

def cData28402 : TypedTerm cData28315 cData4 :=
  (.neg cData28398)

def cData28403 : TypedTerm cData28315 cData4 :=
  (.add cData28363 cData28402)

def cData28404 : TypedTerm cData28315 cData4 :=
  (.mul cData28403 cData28403)

def cData28405 : TypedTerm cData28315 cData4 :=
  (.mul cData28404 cData28403)

def cData28406 : TypedTerm cData28315 cData4 :=
  (.inv cData28405)

def cData28407 : TypedTerm cData28315 cData4 :=
  (.ite cData28362 cData28401 cData28406)

def cData28408 : TypedTerm cData28315 cData4 :=
  (.mul cData28317 cData28407)

def cData28409 : TypedTerm cData28313 cData4 :=
  (.sum cData28314 cData28408)

def cData28410 : TypedFormula cData28313 :=
  (.eq cData28382 cData28409)

def cData28411 : TypedFormula cData26018 :=
  (.all cData16 cData28410)

def cData28412 : TypedFormula cData13748 :=
  (.all cData5 cData28411)

def cData28413 : List Ty :=
  [cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28414 : List Ty :=
  [cData5, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28415 : List Ty :=
  [cData16, cData5, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28416 : TypedTerm cData28415 cData16 :=
  (.bound .zero)

def cData28417 : List Ty :=
  [cData15, cData16, cData5, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28418 : TypedTerm cData28417 cData15 :=
  (.bound .zero)

def cData28419 : TypedTerm cData28417 cData4 :=
  (.fst cData28418)

def cData28420 : TypedTerm cData28417 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28421 : TypedTerm cData28417 cData11 :=
  (.snd cData28420)

def cData28422 : TypedTerm cData28417 cData10 :=
  (.snd cData28421)

def cData28423 : TypedTerm cData28417 cData5 :=
  (.fst cData28422)

def cData28424 : TypedTerm cData28417 cData4 :=
  (.fst cData28423)

def cData28425 : TypedTerm cData28417 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData28426 : TypedTerm cData28417 cData4 :=
  (.fst cData28425)

def cData28427 : TypedTerm cData28417 cData4 :=
  (.star cData28426)

def cData28428 : TypedTerm cData28417 cData4 :=
  (.mul cData28424 cData28427)

def cData28429 : TypedTerm cData28417 cData4 :=
  (.star cData28424)

def cData28430 : TypedTerm cData28417 cData4 :=
  (.mul cData28426 cData28429)

def cData28431 : TypedTerm cData28417 cData4 :=
  (.neg cData28430)

def cData28432 : TypedTerm cData28417 cData4 :=
  (.add cData28428 cData28431)

def cData28433 : TypedTerm cData28417 cData4 :=
  (.snd cData28423)

def cData28434 : TypedTerm cData28417 cData4 :=
  (.snd cData28425)

def cData28435 : TypedTerm cData28417 cData4 :=
  (.star cData28434)

def cData28436 : TypedTerm cData28417 cData4 :=
  (.mul cData28433 cData28435)

def cData28437 : TypedTerm cData28417 cData4 :=
  (.star cData28433)

def cData28438 : TypedTerm cData28417 cData4 :=
  (.mul cData28434 cData28437)

def cData28439 : TypedTerm cData28417 cData4 :=
  (.neg cData28438)

def cData28440 : TypedTerm cData28417 cData4 :=
  (.add cData28436 cData28439)

def cData28441 : TypedTerm cData28417 cData4 :=
  (.add cData28432 cData28440)

def cData28442 : TypedTerm cData28417 cData4 :=
  (.add cData28432 cData28441)

def cData28443 : TypedTerm cData28417 cData5 :=
  (.snd cData28418)

def cData28444 : TypedTerm cData28417 cData4 :=
  (.fst cData28443)

def cData28445 : TypedTerm cData28417 cData4 :=
  (.mul cData28442 cData28444)

def cData28446 : TypedTerm cData28417 cData4 :=
  (.mul cData28424 cData28435)

def cData28447 : TypedTerm cData28417 cData4 :=
  (.mul cData28426 cData28437)

def cData28448 : TypedTerm cData28417 cData4 :=
  (.neg cData28447)

def cData28449 : TypedTerm cData28417 cData4 :=
  (.add cData28446 cData28448)

def cData28450 : TypedTerm cData28417 cData4 :=
  (.snd cData28443)

def cData28451 : TypedTerm cData28417 cData4 :=
  (.mul cData28449 cData28450)

def cData28452 : TypedTerm cData28417 cData4 :=
  (.add cData28445 cData28451)

def cData28453 : TypedTerm cData28417 cData4 :=
  (.mul cData28433 cData28427)

def cData28454 : TypedTerm cData28417 cData4 :=
  (.mul cData28434 cData28429)

def cData28455 : TypedTerm cData28417 cData4 :=
  (.neg cData28454)

def cData28456 : TypedTerm cData28417 cData4 :=
  (.add cData28453 cData28455)

def cData28457 : TypedTerm cData28417 cData4 :=
  (.mul cData28456 cData28444)

def cData28458 : TypedTerm cData28417 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28459 : TypedTerm cData28417 cData4 :=
  (.mul cData28458 cData28450)

def cData28460 : TypedTerm cData28417 cData4 :=
  (.add cData28457 cData28459)

def cData28461 : TypedTerm cData28417 cData5 :=
  (.pair cData28452 cData28460)

def cData28462 : TypedTerm cData28417 cData15 :=
  (.pair cData28419 cData28461)

def cData28463 : TypedTerm cData28415 cData16 :=
  (.map cData28416 cData28462)

def cData28464 : TypedTerm cData28417 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData28465 : TypedTerm cData28417 cData4 :=
  .one

def cData28466 : TypedTerm cData28417 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28467 : TypedTerm cData28417 cData4 :=
  (.fst cData28466)

def cData28468 : TypedTerm cData28417 cData4 :=
  (.star cData28444)

def cData28469 : TypedTerm cData28417 cData4 :=
  (.mul cData28467 cData28468)

def cData28470 : TypedTerm cData28417 cData4 :=
  (.snd cData28466)

def cData28471 : TypedTerm cData28417 cData4 :=
  (.star cData28450)

def cData28472 : TypedTerm cData28417 cData4 :=
  (.mul cData28470 cData28471)

def cData28473 : TypedTerm cData28417 cData4 :=
  (.add cData28469 cData28472)

def cData28474 : TypedTerm cData28417 cData4 :=
  (.add cData28465 cData28473)

def cData28475 : TypedTerm cData28417 cData4 :=
  (.mul cData28474 cData28474)

def cData28476 : TypedTerm cData28417 cData4 :=
  (.mul cData28475 cData28474)

def cData28477 : TypedTerm cData28417 cData4 :=
  (.neg cData28473)

def cData28478 : TypedTerm cData28417 cData4 :=
  (.add cData28465 cData28477)

def cData28479 : TypedTerm cData28417 cData4 :=
  (.mul cData28478 cData28478)

def cData28480 : TypedTerm cData28417 cData4 :=
  (.mul cData28479 cData28478)

def cData28481 : TypedTerm cData28417 cData4 :=
  (.inv cData28480)

def cData28482 : TypedTerm cData28417 cData4 :=
  (.ite cData28464 cData28476 cData28481)

def cData28483 : TypedTerm cData28417 cData4 :=
  (.mul cData28419 cData28482)

def cData28484 : TypedTerm cData28415 cData4 :=
  (.sum cData28463 cData28483)

def cData28485 : TypedTerm cData28417 cData4 :=
  (.star cData28442)

def cData28486 : TypedTerm cData28417 cData4 :=
  (.mul cData28485 cData28467)

def cData28487 : TypedTerm cData28417 cData4 :=
  (.star cData28456)

def cData28488 : TypedTerm cData28417 cData4 :=
  (.mul cData28487 cData28470)

def cData28489 : TypedTerm cData28417 cData4 :=
  (.add cData28486 cData28488)

def cData28490 : TypedTerm cData28417 cData4 :=
  (.star cData28449)

def cData28491 : TypedTerm cData28417 cData4 :=
  (.mul cData28490 cData28467)

def cData28492 : TypedTerm cData28417 cData4 :=
  (.star cData28458)

def cData28493 : TypedTerm cData28417 cData4 :=
  (.mul cData28492 cData28470)

def cData28494 : TypedTerm cData28417 cData4 :=
  (.add cData28491 cData28493)

def cData28495 : TypedTerm cData28417 cData5 :=
  (.pair cData28489 cData28494)

def cData28496 : TypedTerm cData28417 cData4 :=
  (.fst cData28495)

def cData28497 : TypedTerm cData28417 cData4 :=
  (.mul cData28496 cData28468)

def cData28498 : TypedTerm cData28417 cData4 :=
  (.snd cData28495)

def cData28499 : TypedTerm cData28417 cData4 :=
  (.mul cData28498 cData28471)

def cData28500 : TypedTerm cData28417 cData4 :=
  (.add cData28497 cData28499)

def cData28501 : TypedTerm cData28417 cData4 :=
  (.add cData28465 cData28500)

def cData28502 : TypedTerm cData28417 cData4 :=
  (.mul cData28501 cData28501)

def cData28503 : TypedTerm cData28417 cData4 :=
  (.mul cData28502 cData28501)

def cData28504 : TypedTerm cData28417 cData4 :=
  (.neg cData28500)

def cData28505 : TypedTerm cData28417 cData4 :=
  (.add cData28465 cData28504)

def cData28506 : TypedTerm cData28417 cData4 :=
  (.mul cData28505 cData28505)

def cData28507 : TypedTerm cData28417 cData4 :=
  (.mul cData28506 cData28505)

def cData28508 : TypedTerm cData28417 cData4 :=
  (.inv cData28507)

def cData28509 : TypedTerm cData28417 cData4 :=
  (.ite cData28464 cData28503 cData28508)

def cData28510 : TypedTerm cData28417 cData4 :=
  (.mul cData28419 cData28509)

def cData28511 : TypedTerm cData28415 cData4 :=
  (.sum cData28416 cData28510)

def cData28512 : TypedFormula cData28415 :=
  (.eq cData28484 cData28511)

def cData28513 : TypedFormula cData28414 :=
  (.all cData16 cData28512)

def cData28514 : TypedFormula cData28413 :=
  (.all cData5 cData28513)

def cData28515 : TypedFormula cData13748 :=
  (.all cData4 cData28514)

def cData28516 : List Ty :=
  [cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28517 : List Ty :=
  [cData5, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28518 : List Ty :=
  [cData16, cData5, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28519 : TypedTerm cData28518 cData16 :=
  (.bound .zero)

def cData28520 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28521 : TypedTerm cData28520 cData15 :=
  (.bound .zero)

def cData28522 : TypedTerm cData28520 cData4 :=
  (.fst cData28521)

def cData28523 : TypedTerm cData28520 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData28524 : TypedTerm cData28520 cData11 :=
  (.snd cData28523)

def cData28525 : TypedTerm cData28520 cData10 :=
  (.snd cData28524)

def cData28526 : TypedTerm cData28520 cData5 :=
  (.fst cData28525)

def cData28527 : TypedTerm cData28520 cData4 :=
  (.fst cData28526)

def cData28528 : TypedTerm cData28520 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28529 : TypedTerm cData28520 cData4 :=
  (.fst cData28528)

def cData28530 : TypedTerm cData28520 cData4 :=
  (.star cData28529)

def cData28531 : TypedTerm cData28520 cData4 :=
  (.mul cData28527 cData28530)

def cData28532 : TypedTerm cData28520 cData4 :=
  (.star cData28527)

def cData28533 : TypedTerm cData28520 cData4 :=
  (.mul cData28529 cData28532)

def cData28534 : TypedTerm cData28520 cData4 :=
  (.neg cData28533)

def cData28535 : TypedTerm cData28520 cData4 :=
  (.add cData28531 cData28534)

def cData28536 : TypedTerm cData28520 cData4 :=
  (.snd cData28526)

def cData28537 : TypedTerm cData28520 cData4 :=
  (.snd cData28528)

def cData28538 : TypedTerm cData28520 cData4 :=
  (.star cData28537)

def cData28539 : TypedTerm cData28520 cData4 :=
  (.mul cData28536 cData28538)

def cData28540 : TypedTerm cData28520 cData4 :=
  (.star cData28536)

def cData28541 : TypedTerm cData28520 cData4 :=
  (.mul cData28537 cData28540)

def cData28542 : TypedTerm cData28520 cData4 :=
  (.neg cData28541)

def cData28543 : TypedTerm cData28520 cData4 :=
  (.add cData28539 cData28542)

def cData28544 : TypedTerm cData28520 cData4 :=
  (.add cData28535 cData28543)

def cData28545 : TypedTerm cData28520 cData4 :=
  (.add cData28535 cData28544)

def cData28546 : TypedTerm cData28520 cData5 :=
  (.snd cData28521)

def cData28547 : TypedTerm cData28520 cData4 :=
  (.fst cData28546)

def cData28548 : TypedTerm cData28520 cData4 :=
  (.mul cData28545 cData28547)

def cData28549 : TypedTerm cData28520 cData4 :=
  (.mul cData28527 cData28538)

def cData28550 : TypedTerm cData28520 cData4 :=
  (.mul cData28529 cData28540)

def cData28551 : TypedTerm cData28520 cData4 :=
  (.neg cData28550)

def cData28552 : TypedTerm cData28520 cData4 :=
  (.add cData28549 cData28551)

def cData28553 : TypedTerm cData28520 cData4 :=
  (.snd cData28546)

def cData28554 : TypedTerm cData28520 cData4 :=
  (.mul cData28552 cData28553)

def cData28555 : TypedTerm cData28520 cData4 :=
  (.add cData28548 cData28554)

def cData28556 : TypedTerm cData28520 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData28557 : TypedTerm cData28520 cData4 :=
  (.mul cData28556 cData28547)

def cData28558 : TypedTerm cData28520 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28559 : TypedTerm cData28520 cData4 :=
  (.mul cData28558 cData28553)

def cData28560 : TypedTerm cData28520 cData4 :=
  (.add cData28557 cData28559)

def cData28561 : TypedTerm cData28520 cData5 :=
  (.pair cData28555 cData28560)

def cData28562 : TypedTerm cData28520 cData15 :=
  (.pair cData28522 cData28561)

def cData28563 : TypedTerm cData28518 cData16 :=
  (.map cData28519 cData28562)

def cData28564 : TypedTerm cData28520 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData28565 : TypedTerm cData28520 cData4 :=
  .one

def cData28566 : TypedTerm cData28520 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28567 : TypedTerm cData28520 cData4 :=
  (.fst cData28566)

def cData28568 : TypedTerm cData28520 cData4 :=
  (.star cData28547)

def cData28569 : TypedTerm cData28520 cData4 :=
  (.mul cData28567 cData28568)

def cData28570 : TypedTerm cData28520 cData4 :=
  (.snd cData28566)

def cData28571 : TypedTerm cData28520 cData4 :=
  (.star cData28553)

def cData28572 : TypedTerm cData28520 cData4 :=
  (.mul cData28570 cData28571)

def cData28573 : TypedTerm cData28520 cData4 :=
  (.add cData28569 cData28572)

def cData28574 : TypedTerm cData28520 cData4 :=
  (.add cData28565 cData28573)

def cData28575 : TypedTerm cData28520 cData4 :=
  (.mul cData28574 cData28574)

def cData28576 : TypedTerm cData28520 cData4 :=
  (.mul cData28575 cData28574)

def cData28577 : TypedTerm cData28520 cData4 :=
  (.neg cData28573)

def cData28578 : TypedTerm cData28520 cData4 :=
  (.add cData28565 cData28577)

def cData28579 : TypedTerm cData28520 cData4 :=
  (.mul cData28578 cData28578)

def cData28580 : TypedTerm cData28520 cData4 :=
  (.mul cData28579 cData28578)

def cData28581 : TypedTerm cData28520 cData4 :=
  (.inv cData28580)

def cData28582 : TypedTerm cData28520 cData4 :=
  (.ite cData28564 cData28576 cData28581)

def cData28583 : TypedTerm cData28520 cData4 :=
  (.mul cData28522 cData28582)

def cData28584 : TypedTerm cData28518 cData4 :=
  (.sum cData28563 cData28583)

def cData28585 : TypedTerm cData28520 cData4 :=
  (.star cData28545)

def cData28586 : TypedTerm cData28520 cData4 :=
  (.mul cData28585 cData28567)

def cData28587 : TypedTerm cData28520 cData4 :=
  (.star cData28556)

def cData28588 : TypedTerm cData28520 cData4 :=
  (.mul cData28587 cData28570)

def cData28589 : TypedTerm cData28520 cData4 :=
  (.add cData28586 cData28588)

def cData28590 : TypedTerm cData28520 cData4 :=
  (.star cData28552)

def cData28591 : TypedTerm cData28520 cData4 :=
  (.mul cData28590 cData28567)

def cData28592 : TypedTerm cData28520 cData4 :=
  (.star cData28558)

def cData28593 : TypedTerm cData28520 cData4 :=
  (.mul cData28592 cData28570)

def cData28594 : TypedTerm cData28520 cData4 :=
  (.add cData28591 cData28593)

def cData28595 : TypedTerm cData28520 cData5 :=
  (.pair cData28589 cData28594)

def cData28596 : TypedTerm cData28520 cData4 :=
  (.fst cData28595)

def cData28597 : TypedTerm cData28520 cData4 :=
  (.mul cData28596 cData28568)

def cData28598 : TypedTerm cData28520 cData4 :=
  (.snd cData28595)

def cData28599 : TypedTerm cData28520 cData4 :=
  (.mul cData28598 cData28571)

def cData28600 : TypedTerm cData28520 cData4 :=
  (.add cData28597 cData28599)

def cData28601 : TypedTerm cData28520 cData4 :=
  (.add cData28565 cData28600)

def cData28602 : TypedTerm cData28520 cData4 :=
  (.mul cData28601 cData28601)

def cData28603 : TypedTerm cData28520 cData4 :=
  (.mul cData28602 cData28601)

def cData28604 : TypedTerm cData28520 cData4 :=
  (.neg cData28600)

def cData28605 : TypedTerm cData28520 cData4 :=
  (.add cData28565 cData28604)

def cData28606 : TypedTerm cData28520 cData4 :=
  (.mul cData28605 cData28605)

def cData28607 : TypedTerm cData28520 cData4 :=
  (.mul cData28606 cData28605)

def cData28608 : TypedTerm cData28520 cData4 :=
  (.inv cData28607)

def cData28609 : TypedTerm cData28520 cData4 :=
  (.ite cData28564 cData28603 cData28608)

def cData28610 : TypedTerm cData28520 cData4 :=
  (.mul cData28522 cData28609)

def cData28611 : TypedTerm cData28518 cData4 :=
  (.sum cData28519 cData28610)

def cData28612 : TypedFormula cData28518 :=
  (.eq cData28584 cData28611)

def cData28613 : TypedFormula cData28517 :=
  (.all cData16 cData28612)

def cData28614 : TypedFormula cData28516 :=
  (.all cData5 cData28613)

def cData28615 : TypedFormula cData28413 :=
  (.all cData4 cData28614)

def cData28616 : TypedFormula cData13748 :=
  (.all cData4 cData28615)

def cData28617 : List Ty :=
  [cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28618 : List Ty :=
  [cData5, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28619 : List Ty :=
  [cData16, cData5, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28620 : TypedTerm cData28619 cData16 :=
  (.bound .zero)

def cData28621 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28622 : TypedTerm cData28621 cData15 :=
  (.bound .zero)

def cData28623 : TypedTerm cData28621 cData4 :=
  (.fst cData28622)

def cData28624 : TypedTerm cData28621 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData28625 : TypedTerm cData28621 cData11 :=
  (.snd cData28624)

def cData28626 : TypedTerm cData28621 cData10 :=
  (.snd cData28625)

def cData28627 : TypedTerm cData28621 cData5 :=
  (.fst cData28626)

def cData28628 : TypedTerm cData28621 cData4 :=
  (.fst cData28627)

def cData28629 : TypedTerm cData28621 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData28630 : TypedTerm cData28621 cData4 :=
  (.fst cData28629)

def cData28631 : TypedTerm cData28621 cData4 :=
  (.star cData28630)

def cData28632 : TypedTerm cData28621 cData4 :=
  (.mul cData28628 cData28631)

def cData28633 : TypedTerm cData28621 cData4 :=
  (.star cData28628)

def cData28634 : TypedTerm cData28621 cData4 :=
  (.mul cData28630 cData28633)

def cData28635 : TypedTerm cData28621 cData4 :=
  (.neg cData28634)

def cData28636 : TypedTerm cData28621 cData4 :=
  (.add cData28632 cData28635)

def cData28637 : TypedTerm cData28621 cData4 :=
  (.snd cData28627)

def cData28638 : TypedTerm cData28621 cData4 :=
  (.snd cData28629)

def cData28639 : TypedTerm cData28621 cData4 :=
  (.star cData28638)

def cData28640 : TypedTerm cData28621 cData4 :=
  (.mul cData28637 cData28639)

def cData28641 : TypedTerm cData28621 cData4 :=
  (.star cData28637)

def cData28642 : TypedTerm cData28621 cData4 :=
  (.mul cData28638 cData28641)

def cData28643 : TypedTerm cData28621 cData4 :=
  (.neg cData28642)

def cData28644 : TypedTerm cData28621 cData4 :=
  (.add cData28640 cData28643)

def cData28645 : TypedTerm cData28621 cData4 :=
  (.add cData28636 cData28644)

def cData28646 : TypedTerm cData28621 cData4 :=
  (.add cData28636 cData28645)

def cData28647 : TypedTerm cData28621 cData5 :=
  (.snd cData28622)

def cData28648 : TypedTerm cData28621 cData4 :=
  (.fst cData28647)

def cData28649 : TypedTerm cData28621 cData4 :=
  (.mul cData28646 cData28648)

def cData28650 : TypedTerm cData28621 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData28651 : TypedTerm cData28621 cData4 :=
  (.snd cData28647)

def cData28652 : TypedTerm cData28621 cData4 :=
  (.mul cData28650 cData28651)

def cData28653 : TypedTerm cData28621 cData4 :=
  (.add cData28649 cData28652)

def cData28654 : TypedTerm cData28621 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData28655 : TypedTerm cData28621 cData4 :=
  (.mul cData28654 cData28648)

def cData28656 : TypedTerm cData28621 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28657 : TypedTerm cData28621 cData4 :=
  (.mul cData28656 cData28651)

def cData28658 : TypedTerm cData28621 cData4 :=
  (.add cData28655 cData28657)

def cData28659 : TypedTerm cData28621 cData5 :=
  (.pair cData28653 cData28658)

def cData28660 : TypedTerm cData28621 cData15 :=
  (.pair cData28623 cData28659)

def cData28661 : TypedTerm cData28619 cData16 :=
  (.map cData28620 cData28660)

def cData28662 : TypedTerm cData28621 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData28663 : TypedTerm cData28621 cData4 :=
  .one

def cData28664 : TypedTerm cData28621 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28665 : TypedTerm cData28621 cData4 :=
  (.fst cData28664)

def cData28666 : TypedTerm cData28621 cData4 :=
  (.star cData28648)

def cData28667 : TypedTerm cData28621 cData4 :=
  (.mul cData28665 cData28666)

def cData28668 : TypedTerm cData28621 cData4 :=
  (.snd cData28664)

def cData28669 : TypedTerm cData28621 cData4 :=
  (.star cData28651)

def cData28670 : TypedTerm cData28621 cData4 :=
  (.mul cData28668 cData28669)

def cData28671 : TypedTerm cData28621 cData4 :=
  (.add cData28667 cData28670)

def cData28672 : TypedTerm cData28621 cData4 :=
  (.add cData28663 cData28671)

def cData28673 : TypedTerm cData28621 cData4 :=
  (.mul cData28672 cData28672)

def cData28674 : TypedTerm cData28621 cData4 :=
  (.mul cData28673 cData28672)

def cData28675 : TypedTerm cData28621 cData4 :=
  (.neg cData28671)

def cData28676 : TypedTerm cData28621 cData4 :=
  (.add cData28663 cData28675)

def cData28677 : TypedTerm cData28621 cData4 :=
  (.mul cData28676 cData28676)

def cData28678 : TypedTerm cData28621 cData4 :=
  (.mul cData28677 cData28676)

def cData28679 : TypedTerm cData28621 cData4 :=
  (.inv cData28678)

def cData28680 : TypedTerm cData28621 cData4 :=
  (.ite cData28662 cData28674 cData28679)

def cData28681 : TypedTerm cData28621 cData4 :=
  (.mul cData28623 cData28680)

def cData28682 : TypedTerm cData28619 cData4 :=
  (.sum cData28661 cData28681)

def cData28683 : TypedTerm cData28621 cData4 :=
  (.star cData28646)

def cData28684 : TypedTerm cData28621 cData4 :=
  (.mul cData28683 cData28665)

def cData28685 : TypedTerm cData28621 cData4 :=
  (.star cData28654)

def cData28686 : TypedTerm cData28621 cData4 :=
  (.mul cData28685 cData28668)

def cData28687 : TypedTerm cData28621 cData4 :=
  (.add cData28684 cData28686)

def cData28688 : TypedTerm cData28621 cData4 :=
  (.star cData28650)

def cData28689 : TypedTerm cData28621 cData4 :=
  (.mul cData28688 cData28665)

def cData28690 : TypedTerm cData28621 cData4 :=
  (.star cData28656)

def cData28691 : TypedTerm cData28621 cData4 :=
  (.mul cData28690 cData28668)

def cData28692 : TypedTerm cData28621 cData4 :=
  (.add cData28689 cData28691)

def cData28693 : TypedTerm cData28621 cData5 :=
  (.pair cData28687 cData28692)

def cData28694 : TypedTerm cData28621 cData4 :=
  (.fst cData28693)

def cData28695 : TypedTerm cData28621 cData4 :=
  (.mul cData28694 cData28666)

def cData28696 : TypedTerm cData28621 cData4 :=
  (.snd cData28693)

def cData28697 : TypedTerm cData28621 cData4 :=
  (.mul cData28696 cData28669)

def cData28698 : TypedTerm cData28621 cData4 :=
  (.add cData28695 cData28697)

def cData28699 : TypedTerm cData28621 cData4 :=
  (.add cData28663 cData28698)

def cData28700 : TypedTerm cData28621 cData4 :=
  (.mul cData28699 cData28699)

def cData28701 : TypedTerm cData28621 cData4 :=
  (.mul cData28700 cData28699)

def cData28702 : TypedTerm cData28621 cData4 :=
  (.neg cData28698)

def cData28703 : TypedTerm cData28621 cData4 :=
  (.add cData28663 cData28702)

def cData28704 : TypedTerm cData28621 cData4 :=
  (.mul cData28703 cData28703)

def cData28705 : TypedTerm cData28621 cData4 :=
  (.mul cData28704 cData28703)

def cData28706 : TypedTerm cData28621 cData4 :=
  (.inv cData28705)

def cData28707 : TypedTerm cData28621 cData4 :=
  (.ite cData28662 cData28701 cData28706)

def cData28708 : TypedTerm cData28621 cData4 :=
  (.mul cData28623 cData28707)

def cData28709 : TypedTerm cData28619 cData4 :=
  (.sum cData28620 cData28708)

def cData28710 : TypedFormula cData28619 :=
  (.eq cData28682 cData28709)

def cData28711 : TypedFormula cData28618 :=
  (.all cData16 cData28710)

def cData28712 : TypedFormula cData28617 :=
  (.all cData5 cData28711)

def cData28713 : TypedFormula cData28516 :=
  (.all cData4 cData28712)

def cData28714 : TypedFormula cData28413 :=
  (.all cData4 cData28713)

def cData28715 : TypedFormula cData13748 :=
  (.all cData4 cData28714)

def cData28716 : List Ty :=
  [cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28717 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28718 : List Ty :=
  [cData16, cData5, cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28719 : TypedTerm cData28718 cData16 :=
  (.bound .zero)

def cData28720 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28721 : TypedTerm cData28720 cData15 :=
  (.bound .zero)

def cData28722 : TypedTerm cData28720 cData4 :=
  (.fst cData28721)

def cData28723 : TypedTerm cData28720 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData28724 : TypedTerm cData28720 cData5 :=
  (.snd cData28721)

def cData28725 : TypedTerm cData28720 cData4 :=
  (.fst cData28724)

def cData28726 : TypedTerm cData28720 cData4 :=
  (.mul cData28723 cData28725)

def cData28727 : TypedTerm cData28720 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData28728 : TypedTerm cData28720 cData4 :=
  (.snd cData28724)

def cData28729 : TypedTerm cData28720 cData4 :=
  (.mul cData28727 cData28728)

def cData28730 : TypedTerm cData28720 cData4 :=
  (.add cData28726 cData28729)

def cData28731 : TypedTerm cData28720 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData28732 : TypedTerm cData28720 cData4 :=
  (.mul cData28731 cData28725)

def cData28733 : TypedTerm cData28720 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28734 : TypedTerm cData28720 cData4 :=
  (.mul cData28733 cData28728)

def cData28735 : TypedTerm cData28720 cData4 :=
  (.add cData28732 cData28734)

def cData28736 : TypedTerm cData28720 cData5 :=
  (.pair cData28730 cData28735)

def cData28737 : TypedTerm cData28720 cData15 :=
  (.pair cData28722 cData28736)

def cData28738 : TypedTerm cData28718 cData16 :=
  (.map cData28719 cData28737)

def cData28739 : TypedTerm cData28720 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData28740 : TypedTerm cData28720 cData4 :=
  .one

def cData28741 : TypedTerm cData28720 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28742 : TypedTerm cData28720 cData4 :=
  (.fst cData28741)

def cData28743 : TypedTerm cData28720 cData4 :=
  (.star cData28725)

def cData28744 : TypedTerm cData28720 cData4 :=
  (.mul cData28742 cData28743)

def cData28745 : TypedTerm cData28720 cData4 :=
  (.snd cData28741)

def cData28746 : TypedTerm cData28720 cData4 :=
  (.star cData28728)

def cData28747 : TypedTerm cData28720 cData4 :=
  (.mul cData28745 cData28746)

def cData28748 : TypedTerm cData28720 cData4 :=
  (.add cData28744 cData28747)

def cData28749 : TypedTerm cData28720 cData4 :=
  (.add cData28740 cData28748)

def cData28750 : TypedTerm cData28720 cData4 :=
  (.mul cData28749 cData28749)

def cData28751 : TypedTerm cData28720 cData4 :=
  (.mul cData28750 cData28749)

def cData28752 : TypedTerm cData28720 cData4 :=
  (.neg cData28748)

def cData28753 : TypedTerm cData28720 cData4 :=
  (.add cData28740 cData28752)

def cData28754 : TypedTerm cData28720 cData4 :=
  (.mul cData28753 cData28753)

def cData28755 : TypedTerm cData28720 cData4 :=
  (.mul cData28754 cData28753)

def cData28756 : TypedTerm cData28720 cData4 :=
  (.inv cData28755)

def cData28757 : TypedTerm cData28720 cData4 :=
  (.ite cData28739 cData28751 cData28756)

def cData28758 : TypedTerm cData28720 cData4 :=
  (.mul cData28722 cData28757)

def cData28759 : TypedTerm cData28718 cData4 :=
  (.sum cData28738 cData28758)

def cData28760 : TypedTerm cData28720 cData4 :=
  (.star cData28723)

def cData28761 : TypedTerm cData28720 cData4 :=
  (.mul cData28760 cData28742)

def cData28762 : TypedTerm cData28720 cData4 :=
  (.star cData28731)

def cData28763 : TypedTerm cData28720 cData4 :=
  (.mul cData28762 cData28745)

def cData28764 : TypedTerm cData28720 cData4 :=
  (.add cData28761 cData28763)

def cData28765 : TypedTerm cData28720 cData4 :=
  (.star cData28727)

def cData28766 : TypedTerm cData28720 cData4 :=
  (.mul cData28765 cData28742)

def cData28767 : TypedTerm cData28720 cData4 :=
  (.star cData28733)

def cData28768 : TypedTerm cData28720 cData4 :=
  (.mul cData28767 cData28745)

def cData28769 : TypedTerm cData28720 cData4 :=
  (.add cData28766 cData28768)

def cData28770 : TypedTerm cData28720 cData5 :=
  (.pair cData28764 cData28769)

def cData28771 : TypedTerm cData28720 cData4 :=
  (.fst cData28770)

def cData28772 : TypedTerm cData28720 cData4 :=
  (.mul cData28771 cData28743)

def cData28773 : TypedTerm cData28720 cData4 :=
  (.snd cData28770)

def cData28774 : TypedTerm cData28720 cData4 :=
  (.mul cData28773 cData28746)

def cData28775 : TypedTerm cData28720 cData4 :=
  (.add cData28772 cData28774)

def cData28776 : TypedTerm cData28720 cData4 :=
  (.add cData28740 cData28775)

def cData28777 : TypedTerm cData28720 cData4 :=
  (.mul cData28776 cData28776)

def cData28778 : TypedTerm cData28720 cData4 :=
  (.mul cData28777 cData28776)

def cData28779 : TypedTerm cData28720 cData4 :=
  (.neg cData28775)

def cData28780 : TypedTerm cData28720 cData4 :=
  (.add cData28740 cData28779)

def cData28781 : TypedTerm cData28720 cData4 :=
  (.mul cData28780 cData28780)

def cData28782 : TypedTerm cData28720 cData4 :=
  (.mul cData28781 cData28780)

def cData28783 : TypedTerm cData28720 cData4 :=
  (.inv cData28782)

def cData28784 : TypedTerm cData28720 cData4 :=
  (.ite cData28739 cData28778 cData28783)

def cData28785 : TypedTerm cData28720 cData4 :=
  (.mul cData28722 cData28784)

def cData28786 : TypedTerm cData28718 cData4 :=
  (.sum cData28719 cData28785)

def cData28787 : TypedFormula cData28718 :=
  (.eq cData28759 cData28786)

def cData28788 : TypedFormula cData28717 :=
  (.all cData16 cData28787)

def cData28789 : TypedFormula cData28716 :=
  (.all cData5 cData28788)

def cData28790 : TypedFormula cData28617 :=
  (.all cData4 cData28789)

def cData28791 : TypedFormula cData28516 :=
  (.all cData4 cData28790)

def cData28792 : TypedFormula cData28413 :=
  (.all cData4 cData28791)

def cData28793 : TypedFormula cData13748 :=
  (.all cData4 cData28792)

def cData28794 : List Ty :=
  [cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28795 : List Ty :=
  [cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28796 : List Ty :=
  [cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28797 : List Ty :=
  [cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28798 : List Ty :=
  [cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28799 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28800 : List Ty :=
  [cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28801 : TypedTerm cData28800 cData16 :=
  (.bound .zero)

def cData28802 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28803 : TypedTerm cData28802 cData15 :=
  (.bound .zero)

def cData28804 : TypedTerm cData28802 cData4 :=
  (.fst cData28803)

def cData28805 : TypedTerm cData28802 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData28806 : TypedTerm cData28802 cData5 :=
  (.snd cData28803)

def cData28807 : TypedTerm cData28802 cData4 :=
  (.fst cData28806)

def cData28808 : TypedTerm cData28802 cData4 :=
  (.mul cData28805 cData28807)

def cData28809 : TypedTerm cData28802 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData28810 : TypedTerm cData28802 cData4 :=
  (.snd cData28806)

def cData28811 : TypedTerm cData28802 cData4 :=
  (.mul cData28809 cData28810)

def cData28812 : TypedTerm cData28802 cData4 :=
  (.add cData28808 cData28811)

def cData28813 : TypedTerm cData28802 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData28814 : TypedTerm cData28802 cData4 :=
  (.mul cData28813 cData28807)

def cData28815 : TypedTerm cData28802 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28816 : TypedTerm cData28802 cData4 :=
  (.mul cData28815 cData28810)

def cData28817 : TypedTerm cData28802 cData4 :=
  (.add cData28814 cData28816)

def cData28818 : TypedTerm cData28802 cData5 :=
  (.pair cData28812 cData28817)

def cData28819 : TypedTerm cData28802 cData15 :=
  (.pair cData28804 cData28818)

def cData28820 : TypedTerm cData28800 cData16 :=
  (.map cData28801 cData28819)

def cData28821 : TypedTerm cData28802 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData28822 : TypedTerm cData28802 cData4 :=
  .one

def cData28823 : TypedTerm cData28802 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData28824 : TypedTerm cData28802 cData4 :=
  (.fst cData28823)

def cData28825 : TypedTerm cData28802 cData4 :=
  (.star cData28807)

def cData28826 : TypedTerm cData28802 cData4 :=
  (.mul cData28824 cData28825)

def cData28827 : TypedTerm cData28802 cData4 :=
  (.snd cData28823)

def cData28828 : TypedTerm cData28802 cData4 :=
  (.star cData28810)

def cData28829 : TypedTerm cData28802 cData4 :=
  (.mul cData28827 cData28828)

def cData28830 : TypedTerm cData28802 cData4 :=
  (.add cData28826 cData28829)

def cData28831 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData28830)

def cData28832 : TypedTerm cData28802 cData4 :=
  (.mul cData28831 cData28831)

def cData28833 : TypedTerm cData28802 cData4 :=
  (.mul cData28832 cData28831)

def cData28834 : TypedTerm cData28802 cData4 :=
  (.neg cData28830)

def cData28835 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData28834)

def cData28836 : TypedTerm cData28802 cData4 :=
  (.mul cData28835 cData28835)

def cData28837 : TypedTerm cData28802 cData4 :=
  (.mul cData28836 cData28835)

def cData28838 : TypedTerm cData28802 cData4 :=
  (.inv cData28837)

def cData28839 : TypedTerm cData28802 cData4 :=
  (.ite cData28821 cData28833 cData28838)

def cData28840 : TypedTerm cData28802 cData4 :=
  (.mul cData28804 cData28839)

def cData28841 : TypedTerm cData28800 cData4 :=
  (.sum cData28820 cData28840)

def cData28842 : TypedTerm cData28802 cData4 :=
  (.star cData28805)

def cData28843 : TypedTerm cData28802 cData4 :=
  (.mul cData28842 cData28824)

def cData28844 : TypedTerm cData28802 cData4 :=
  (.star cData28813)

def cData28845 : TypedTerm cData28802 cData4 :=
  (.mul cData28844 cData28827)

def cData28846 : TypedTerm cData28802 cData4 :=
  (.add cData28843 cData28845)

def cData28847 : TypedTerm cData28802 cData4 :=
  (.star cData28809)

def cData28848 : TypedTerm cData28802 cData4 :=
  (.mul cData28847 cData28824)

def cData28849 : TypedTerm cData28802 cData4 :=
  (.star cData28815)

def cData28850 : TypedTerm cData28802 cData4 :=
  (.mul cData28849 cData28827)

def cData28851 : TypedTerm cData28802 cData4 :=
  (.add cData28848 cData28850)

def cData28852 : TypedTerm cData28802 cData5 :=
  (.pair cData28846 cData28851)

def cData28853 : TypedTerm cData28802 cData4 :=
  (.fst cData28852)

def cData28854 : TypedTerm cData28802 cData4 :=
  (.mul cData28853 cData28825)

def cData28855 : TypedTerm cData28802 cData4 :=
  (.snd cData28852)

def cData28856 : TypedTerm cData28802 cData4 :=
  (.mul cData28855 cData28828)

def cData28857 : TypedTerm cData28802 cData4 :=
  (.add cData28854 cData28856)

def cData28858 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData28857)

def cData28859 : TypedTerm cData28802 cData4 :=
  (.mul cData28858 cData28858)

def cData28860 : TypedTerm cData28802 cData4 :=
  (.mul cData28859 cData28858)

def cData28861 : TypedTerm cData28802 cData4 :=
  (.neg cData28857)

def cData28862 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData28861)

def cData28863 : TypedTerm cData28802 cData4 :=
  (.mul cData28862 cData28862)

def cData28864 : TypedTerm cData28802 cData4 :=
  (.mul cData28863 cData28862)

def cData28865 : TypedTerm cData28802 cData4 :=
  (.inv cData28864)

def cData28866 : TypedTerm cData28802 cData4 :=
  (.ite cData28821 cData28860 cData28865)

def cData28867 : TypedTerm cData28802 cData4 :=
  (.mul cData28804 cData28866)

def cData28868 : TypedTerm cData28800 cData4 :=
  (.sum cData28801 cData28867)

def cData28869 : TypedFormula cData28800 :=
  (.eq cData28841 cData28868)

def cData28870 : TypedFormula cData28799 :=
  (.all cData16 cData28869)

def cData28871 : TypedFormula cData28798 :=
  (.all cData5 cData28870)

def cData28872 : TypedFormula cData28797 :=
  (.all cData4 cData28871)

def cData28873 : TypedFormula cData28796 :=
  (.all cData4 cData28872)

def cData28874 : TypedFormula cData28795 :=
  (.all cData4 cData28873)

def cData28875 : TypedFormula cData28794 :=
  (.all cData4 cData28874)

def cData28876 : TypedFormula cData13748 :=
  (.all cData2 cData28875)

def cData28877 : TypedTerm cData28794 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData28878 : TypedTerm cData28794 cData11 :=
  (.snd cData28877)

def cData28879 : TypedTerm cData28794 cData10 :=
  (.snd cData28878)

def cData28880 : TypedTerm cData28794 cData9 :=
  (.snd cData28879)

def cData28881 : TypedTerm cData28794 cData8 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28882 : TypedTerm cData28794 cData6 :=
  (.app cData28880 cData28881)

def cData28883 : List Ty :=
  [cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28884 : TypedTerm cData28883 cData16 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData28885 : List Ty :=
  [cData15, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28886 : TypedTerm cData28885 cData15 :=
  (.bound .zero)

def cData28887 : TypedTerm cData28885 cData4 :=
  (.fst cData28886)

def cData28888 : TypedTerm cData28885 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28889 : TypedTerm cData28885 cData4 :=
  .one

def cData28890 : TypedTerm cData28885 cData5 :=
  (.bound (.succ .zero))

def cData28891 : TypedTerm cData28885 cData4 :=
  (.fst cData28890)

def cData28892 : TypedTerm cData28885 cData5 :=
  (.snd cData28886)

def cData28893 : TypedTerm cData28885 cData4 :=
  (.fst cData28892)

def cData28894 : TypedTerm cData28885 cData4 :=
  (.star cData28893)

def cData28895 : TypedTerm cData28885 cData4 :=
  (.mul cData28891 cData28894)

def cData28896 : TypedTerm cData28885 cData4 :=
  (.snd cData28890)

def cData28897 : TypedTerm cData28885 cData4 :=
  (.snd cData28892)

def cData28898 : TypedTerm cData28885 cData4 :=
  (.star cData28897)

def cData28899 : TypedTerm cData28885 cData4 :=
  (.mul cData28896 cData28898)

def cData28900 : TypedTerm cData28885 cData4 :=
  (.add cData28895 cData28899)

def cData28901 : TypedTerm cData28885 cData4 :=
  (.add cData28889 cData28900)

def cData28902 : TypedTerm cData28885 cData4 :=
  (.mul cData28901 cData28901)

def cData28903 : TypedTerm cData28885 cData4 :=
  (.mul cData28902 cData28901)

def cData28904 : TypedTerm cData28885 cData4 :=
  (.neg cData28900)

def cData28905 : TypedTerm cData28885 cData4 :=
  (.add cData28889 cData28904)

def cData28906 : TypedTerm cData28885 cData4 :=
  (.mul cData28905 cData28905)

def cData28907 : TypedTerm cData28885 cData4 :=
  (.mul cData28906 cData28905)

def cData28908 : TypedTerm cData28885 cData4 :=
  (.inv cData28907)

def cData28909 : TypedTerm cData28885 cData4 :=
  (.ite cData28888 cData28903 cData28908)

def cData28910 : TypedTerm cData28885 cData4 :=
  (.mul cData28887 cData28909)

def cData28911 : TypedTerm cData28883 cData4 :=
  (.sum cData28884 cData28910)

def cData28912 : TypedTerm cData28794 cData6 :=
  (.lam cData28911)

def cData28913 : TypedFormula cData28794 :=
  (.eq cData28882 cData28912)

def cData28914 : TypedTerm cData28794 cData5 :=
  (.fst cData28879)

def cData28915 : TypedTerm cData28794 cData4 :=
  (.fst cData28914)

def cData28916 : TypedTerm cData28794 cData4 :=
  (.star cData28915)

def cData28917 : TypedTerm cData28794 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData28918 : TypedTerm cData28794 cData4 :=
  (.fst cData28917)

def cData28919 : TypedTerm cData28794 cData4 :=
  (.mul cData28916 cData28918)

def cData28920 : TypedTerm cData28794 cData4 :=
  (.snd cData28914)

def cData28921 : TypedTerm cData28794 cData4 :=
  (.star cData28920)

def cData28922 : TypedTerm cData28794 cData4 :=
  (.snd cData28917)

def cData28923 : TypedTerm cData28794 cData4 :=
  (.mul cData28921 cData28922)

def cData28924 : TypedTerm cData28794 cData4 :=
  (.add cData28919 cData28923)

def cData28925 : TypedTerm cData28794 cData4 :=
  .zero

def cData28926 : TypedFormula cData28794 :=
  (.eq cData28924 cData28925)

def cData28927 : TypedTerm cData28794 cData4 :=
  (.mul cData28915 cData28922)

def cData28928 : TypedTerm cData28794 cData4 :=
  (.mul cData28920 cData28918)

def cData28929 : TypedTerm cData28794 cData4 :=
  (.neg cData28928)

def cData28930 : TypedTerm cData28794 cData4 :=
  (.add cData28927 cData28929)

def cData28931 : TypedTerm cData28794 cData4 :=
  (.fst cData28878)

def cData28932 : TypedFormula cData28794 :=
  (.eq cData28930 cData28931)

def cData28933 : TypedFormula cData28794 :=
  (.conj cData28926 cData28932)

def cData28934 : TypedTerm cData28794 cData7 :=
  (.fst cData28877)

def cData28935 : List Ty :=
  [cData5, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28936 : TypedTerm cData28935 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData28937 : TypedTerm cData28935 cData4 :=
  .one

def cData28938 : TypedTerm cData28935 cData5 :=
  (.bound (.succ .zero))

def cData28939 : TypedTerm cData28935 cData4 :=
  (.fst cData28938)

def cData28940 : TypedTerm cData28935 cData5 :=
  (.bound .zero)

def cData28941 : TypedTerm cData28935 cData4 :=
  (.fst cData28940)

def cData28942 : TypedTerm cData28935 cData4 :=
  (.star cData28941)

def cData28943 : TypedTerm cData28935 cData4 :=
  (.mul cData28939 cData28942)

def cData28944 : TypedTerm cData28935 cData4 :=
  (.snd cData28938)

def cData28945 : TypedTerm cData28935 cData4 :=
  (.snd cData28940)

def cData28946 : TypedTerm cData28935 cData4 :=
  (.star cData28945)

def cData28947 : TypedTerm cData28935 cData4 :=
  (.mul cData28944 cData28946)

def cData28948 : TypedTerm cData28935 cData4 :=
  (.add cData28943 cData28947)

def cData28949 : TypedTerm cData28935 cData4 :=
  (.add cData28937 cData28948)

def cData28950 : TypedTerm cData28935 cData4 :=
  (.mul cData28949 cData28949)

def cData28951 : TypedTerm cData28935 cData4 :=
  (.mul cData28950 cData28949)

def cData28952 : TypedTerm cData28935 cData4 :=
  (.neg cData28948)

def cData28953 : TypedTerm cData28935 cData4 :=
  (.add cData28937 cData28952)

def cData28954 : TypedTerm cData28935 cData4 :=
  (.mul cData28953 cData28953)

def cData28955 : TypedTerm cData28935 cData4 :=
  (.mul cData28954 cData28953)

def cData28956 : TypedTerm cData28935 cData4 :=
  (.inv cData28955)

def cData28957 : TypedTerm cData28935 cData4 :=
  (.ite cData28936 cData28951 cData28956)

def cData28958 : TypedTerm cData28883 cData6 :=
  (.lam cData28957)

def cData28959 : TypedTerm cData28794 cData7 :=
  (.lam cData28958)

def cData28960 : TypedFormula cData28794 :=
  (.eq cData28934 cData28959)

def cData28961 : TypedTerm cData28794 cData4 :=
  (.star cData28931)

def cData28962 : TypedTerm cData28794 cData4 :=
  (.mul cData28961 cData28931)

def cData28963 : TypedTerm cData28794 cData4 :=
  .one

def cData28964 : TypedFormula cData28794 :=
  (.eq cData28962 cData28963)

def cData28965 : TypedTerm cData28794 cData4 :=
  (.mul cData28916 cData28915)

def cData28966 : TypedTerm cData28794 cData4 :=
  (.mul cData28921 cData28920)

def cData28967 : TypedTerm cData28794 cData4 :=
  (.add cData28965 cData28966)

def cData28968 : TypedFormula cData28794 :=
  (.eq cData28967 cData28963)

def cData28969 : TypedFormula cData28794 :=
  (.conj cData28964 cData28968)

def cData28970 : TypedFormula cData28794 :=
  (.conj cData28960 cData28969)

def cData28971 : List Ty :=
  [cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28972 : List Ty :=
  [cData16, cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28973 : TypedTerm cData28972 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData28974 : TypedTerm cData28972 cData11 :=
  (.snd cData28973)

def cData28975 : TypedTerm cData28972 cData10 :=
  (.snd cData28974)

def cData28976 : TypedTerm cData28972 cData9 :=
  (.snd cData28975)

def cData28977 : TypedTerm cData28972 cData8 :=
  (.bound (.succ .zero))

def cData28978 : TypedTerm cData28972 cData6 :=
  (.app cData28976 cData28977)

def cData28979 : List Ty :=
  [cData5, cData16, cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28980 : TypedTerm cData28979 cData16 :=
  (.bound (.succ .zero))

def cData28981 : List Ty :=
  [cData15, cData5, cData16, cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData28982 : TypedTerm cData28981 cData15 :=
  (.bound .zero)

def cData28983 : TypedTerm cData28981 cData4 :=
  (.fst cData28982)

def cData28984 : TypedTerm cData28981 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData28985 : TypedTerm cData28981 cData4 :=
  .one

def cData28986 : TypedTerm cData28981 cData5 :=
  (.bound (.succ .zero))

def cData28987 : TypedTerm cData28981 cData4 :=
  (.fst cData28986)

def cData28988 : TypedTerm cData28981 cData5 :=
  (.snd cData28982)

def cData28989 : TypedTerm cData28981 cData4 :=
  (.fst cData28988)

def cData28990 : TypedTerm cData28981 cData4 :=
  (.star cData28989)

def cData28991 : TypedTerm cData28981 cData4 :=
  (.mul cData28987 cData28990)

def cData28992 : TypedTerm cData28981 cData4 :=
  (.snd cData28986)

def cData28993 : TypedTerm cData28981 cData4 :=
  (.snd cData28988)

def cData28994 : TypedTerm cData28981 cData4 :=
  (.star cData28993)

def cData28995 : TypedTerm cData28981 cData4 :=
  (.mul cData28992 cData28994)

def cData28996 : TypedTerm cData28981 cData4 :=
  (.add cData28991 cData28995)

def cData28997 : TypedTerm cData28981 cData4 :=
  (.add cData28985 cData28996)

def cData28998 : TypedTerm cData28981 cData4 :=
  (.mul cData28997 cData28997)

def cData28999 : TypedTerm cData28981 cData4 :=
  (.mul cData28998 cData28997)

def cData29000 : TypedTerm cData28981 cData4 :=
  (.neg cData28996)

def cData29001 : TypedTerm cData28981 cData4 :=
  (.add cData28985 cData29000)

def cData29002 : TypedTerm cData28981 cData4 :=
  (.mul cData29001 cData29001)

def cData29003 : TypedTerm cData28981 cData4 :=
  (.mul cData29002 cData29001)

def cData29004 : TypedTerm cData28981 cData4 :=
  (.inv cData29003)

def cData29005 : TypedTerm cData28981 cData4 :=
  (.ite cData28984 cData28999 cData29004)

def cData29006 : TypedTerm cData28981 cData4 :=
  (.mul cData28983 cData29005)

def cData29007 : TypedTerm cData28979 cData4 :=
  (.sum cData28980 cData29006)

def cData29008 : TypedTerm cData28972 cData6 :=
  (.lam cData29007)

def cData29009 : TypedFormula cData28972 :=
  (.eq cData28978 cData29008)

def cData29010 : TypedFormula cData28971 :=
  (.ex cData16 cData29009)

def cData29011 : TypedFormula cData28794 :=
  (.all cData8 cData29010)

def cData29012 : TypedTerm cData28972 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29013 : TypedTerm cData28972 cData12 :=
  (.snd cData29012)

def cData29014 : TypedTerm cData28972 cData11 :=
  (.snd cData29013)

def cData29015 : TypedTerm cData28972 cData10 :=
  (.snd cData29014)

def cData29016 : TypedTerm cData28972 cData9 :=
  (.snd cData29015)

def cData29017 : TypedTerm cData28972 cData6 :=
  (.app cData29016 cData28977)

def cData29018 : TypedTerm cData28981 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData29019 : TypedTerm cData28981 cData4 :=
  (.ite cData29018 cData28999 cData29004)

def cData29020 : TypedTerm cData28981 cData4 :=
  (.mul cData28983 cData29019)

def cData29021 : TypedTerm cData28979 cData4 :=
  (.sum cData28980 cData29020)

def cData29022 : TypedTerm cData28972 cData6 :=
  (.lam cData29021)

def cData29023 : TypedFormula cData28972 :=
  (.eq cData29017 cData29022)

def cData29024 : TypedFormula cData28971 :=
  (.ex cData16 cData29023)

def cData29025 : TypedFormula cData28794 :=
  (.all cData8 cData29024)

def cData29026 : TypedTerm cData28794 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29027 : TypedTerm cData28794 cData7 :=
  (.fst cData29026)

def cData29028 : TypedTerm cData28935 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData29029 : TypedTerm cData28935 cData4 :=
  (.ite cData29028 cData28951 cData28956)

def cData29030 : TypedTerm cData28883 cData6 :=
  (.lam cData29029)

def cData29031 : TypedTerm cData28794 cData7 :=
  (.lam cData29030)

def cData29032 : TypedFormula cData28794 :=
  (.eq cData29027 cData29031)

def cData29033 : TypedTerm cData28794 cData11 :=
  (.snd cData29026)

def cData29034 : TypedTerm cData28794 cData4 :=
  (.fst cData29033)

def cData29035 : TypedTerm cData28794 cData4 :=
  (.star cData29034)

def cData29036 : TypedTerm cData28794 cData4 :=
  (.mul cData29035 cData29034)

def cData29037 : TypedFormula cData28794 :=
  (.eq cData29036 cData28963)

def cData29038 : TypedTerm cData28794 cData10 :=
  (.snd cData29033)

def cData29039 : TypedTerm cData28794 cData5 :=
  (.fst cData29038)

def cData29040 : TypedTerm cData28794 cData4 :=
  (.fst cData29039)

def cData29041 : TypedTerm cData28794 cData4 :=
  (.star cData29040)

def cData29042 : TypedTerm cData28794 cData4 :=
  (.mul cData29041 cData29040)

def cData29043 : TypedTerm cData28794 cData4 :=
  (.snd cData29039)

def cData29044 : TypedTerm cData28794 cData4 :=
  (.star cData29043)

def cData29045 : TypedTerm cData28794 cData4 :=
  (.mul cData29044 cData29043)

def cData29046 : TypedTerm cData28794 cData4 :=
  (.add cData29042 cData29045)

def cData29047 : TypedFormula cData28794 :=
  (.eq cData29046 cData28963)

def cData29048 : TypedFormula cData28794 :=
  (.conj cData29037 cData29047)

def cData29049 : TypedFormula cData28794 :=
  (.conj cData29032 cData29048)

def cData29050 : TypedTerm cData28883 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29051 : TypedTerm cData28883 cData11 :=
  (.snd cData29050)

def cData29052 : TypedTerm cData28883 cData10 :=
  (.snd cData29051)

def cData29053 : TypedTerm cData28883 cData5 :=
  (.fst cData29052)

def cData29054 : TypedTerm cData28883 cData4 :=
  (.fst cData29053)

def cData29055 : TypedTerm cData28883 cData4 :=
  (.star cData29054)

def cData29056 : TypedTerm cData28883 cData5 :=
  (.bound .zero)

def cData29057 : TypedTerm cData28883 cData4 :=
  (.fst cData29056)

def cData29058 : TypedTerm cData28883 cData4 :=
  (.mul cData29055 cData29057)

def cData29059 : TypedTerm cData28883 cData4 :=
  (.snd cData29053)

def cData29060 : TypedTerm cData28883 cData4 :=
  (.star cData29059)

def cData29061 : TypedTerm cData28883 cData4 :=
  (.snd cData29056)

def cData29062 : TypedTerm cData28883 cData4 :=
  (.mul cData29060 cData29061)

def cData29063 : TypedTerm cData28883 cData4 :=
  (.add cData29058 cData29062)

def cData29064 : TypedTerm cData28883 cData4 :=
  .zero

def cData29065 : TypedFormula cData28883 :=
  (.eq cData29063 cData29064)

def cData29066 : TypedTerm cData28883 cData4 :=
  (.mul cData29054 cData29061)

def cData29067 : TypedTerm cData28883 cData4 :=
  (.mul cData29059 cData29057)

def cData29068 : TypedTerm cData28883 cData4 :=
  (.neg cData29067)

def cData29069 : TypedTerm cData28883 cData4 :=
  (.add cData29066 cData29068)

def cData29070 : TypedTerm cData28883 cData4 :=
  (.fst cData29051)

def cData29071 : TypedFormula cData28883 :=
  (.eq cData29069 cData29070)

def cData29072 : TypedFormula cData28883 :=
  (.conj cData29065 cData29071)

def cData29073 : TypedTerm cData28883 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData29074 : TypedTerm cData28883 cData7 :=
  (.fst cData29073)

def cData29075 : List Ty :=
  [cData5, cData5, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29076 : TypedTerm cData29075 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData29077 : TypedTerm cData29075 cData7 :=
  (.fst cData29076)

def cData29078 : TypedTerm cData29075 cData11 :=
  (.snd cData29076)

def cData29079 : TypedTerm cData29075 cData10 :=
  (.snd cData29078)

def cData29080 : TypedTerm cData29075 cData5 :=
  (.fst cData29079)

def cData29081 : TypedTerm cData29075 cData4 :=
  (.fst cData29080)

def cData29082 : TypedTerm cData29075 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData29083 : TypedTerm cData29075 cData4 :=
  (.fst cData29082)

def cData29084 : TypedTerm cData29075 cData4 :=
  (.star cData29083)

def cData29085 : TypedTerm cData29075 cData4 :=
  (.mul cData29081 cData29084)

def cData29086 : TypedTerm cData29075 cData4 :=
  (.star cData29081)

def cData29087 : TypedTerm cData29075 cData4 :=
  (.mul cData29083 cData29086)

def cData29088 : TypedTerm cData29075 cData4 :=
  (.neg cData29087)

def cData29089 : TypedTerm cData29075 cData4 :=
  (.add cData29085 cData29088)

def cData29090 : TypedTerm cData29075 cData4 :=
  (.snd cData29080)

def cData29091 : TypedTerm cData29075 cData4 :=
  (.snd cData29082)

def cData29092 : TypedTerm cData29075 cData4 :=
  (.star cData29091)

def cData29093 : TypedTerm cData29075 cData4 :=
  (.mul cData29090 cData29092)

def cData29094 : TypedTerm cData29075 cData4 :=
  (.star cData29090)

def cData29095 : TypedTerm cData29075 cData4 :=
  (.mul cData29091 cData29094)

def cData29096 : TypedTerm cData29075 cData4 :=
  (.neg cData29095)

def cData29097 : TypedTerm cData29075 cData4 :=
  (.add cData29093 cData29096)

def cData29098 : TypedTerm cData29075 cData4 :=
  (.add cData29089 cData29097)

def cData29099 : TypedTerm cData29075 cData4 :=
  (.add cData29089 cData29098)

def cData29100 : TypedTerm cData29075 cData5 :=
  (.bound (.succ .zero))

def cData29101 : TypedTerm cData29075 cData4 :=
  (.fst cData29100)

def cData29102 : TypedTerm cData29075 cData4 :=
  (.mul cData29099 cData29101)

def cData29103 : TypedTerm cData29075 cData4 :=
  (.mul cData29081 cData29092)

def cData29104 : TypedTerm cData29075 cData4 :=
  (.mul cData29083 cData29094)

def cData29105 : TypedTerm cData29075 cData4 :=
  (.neg cData29104)

def cData29106 : TypedTerm cData29075 cData4 :=
  (.add cData29103 cData29105)

def cData29107 : TypedTerm cData29075 cData4 :=
  (.snd cData29100)

def cData29108 : TypedTerm cData29075 cData4 :=
  (.mul cData29106 cData29107)

def cData29109 : TypedTerm cData29075 cData4 :=
  (.add cData29102 cData29108)

def cData29110 : TypedTerm cData29075 cData4 :=
  (.mul cData29090 cData29084)

def cData29111 : TypedTerm cData29075 cData4 :=
  (.mul cData29091 cData29086)

def cData29112 : TypedTerm cData29075 cData4 :=
  (.neg cData29111)

def cData29113 : TypedTerm cData29075 cData4 :=
  (.add cData29110 cData29112)

def cData29114 : TypedTerm cData29075 cData4 :=
  (.mul cData29113 cData29101)

def cData29115 : TypedTerm cData29075 cData4 :=
  (.add cData29097 cData29098)

def cData29116 : TypedTerm cData29075 cData4 :=
  (.mul cData29115 cData29107)

def cData29117 : TypedTerm cData29075 cData4 :=
  (.add cData29114 cData29116)

def cData29118 : TypedTerm cData29075 cData5 :=
  (.pair cData29109 cData29117)

def cData29119 : TypedTerm cData29075 cData6 :=
  (.app cData29077 cData29118)

def cData29120 : TypedTerm cData29075 cData5 :=
  (.bound .zero)

def cData29121 : TypedTerm cData29075 cData4 :=
  (.fst cData29120)

def cData29122 : TypedTerm cData29075 cData4 :=
  (.mul cData29099 cData29121)

def cData29123 : TypedTerm cData29075 cData4 :=
  (.snd cData29120)

def cData29124 : TypedTerm cData29075 cData4 :=
  (.mul cData29106 cData29123)

def cData29125 : TypedTerm cData29075 cData4 :=
  (.add cData29122 cData29124)

def cData29126 : TypedTerm cData29075 cData4 :=
  (.mul cData29113 cData29121)

def cData29127 : TypedTerm cData29075 cData4 :=
  (.mul cData29115 cData29123)

def cData29128 : TypedTerm cData29075 cData4 :=
  (.add cData29126 cData29127)

def cData29129 : TypedTerm cData29075 cData5 :=
  (.pair cData29125 cData29128)

def cData29130 : TypedTerm cData29075 cData4 :=
  (.app cData29119 cData29129)

def cData29131 : TypedTerm cData28935 cData6 :=
  (.lam cData29130)

def cData29132 : TypedTerm cData28883 cData7 :=
  (.lam cData29131)

def cData29133 : TypedFormula cData28883 :=
  (.eq cData29074 cData29132)

def cData29134 : TypedTerm cData28883 cData12 :=
  (.snd cData29073)

def cData29135 : TypedTerm cData28883 cData7 :=
  (.fst cData29134)

def cData29136 : TypedFormula cData28883 :=
  (.eq cData29135 cData29074)

def cData29137 : TypedTerm cData28883 cData11 :=
  (.snd cData29134)

def cData29138 : TypedTerm cData28883 cData4 :=
  (.fst cData29137)

def cData29139 : TypedFormula cData28883 :=
  (.eq cData29138 cData29070)

def cData29140 : TypedTerm cData28883 cData10 :=
  (.snd cData29137)

def cData29141 : TypedTerm cData28883 cData5 :=
  (.fst cData29140)

def cData29142 : TypedTerm cData28883 cData4 :=
  (.star cData29057)

def cData29143 : TypedTerm cData28883 cData4 :=
  (.mul cData29054 cData29142)

def cData29144 : TypedTerm cData28883 cData4 :=
  (.mul cData29057 cData29055)

def cData29145 : TypedTerm cData28883 cData4 :=
  (.neg cData29144)

def cData29146 : TypedTerm cData28883 cData4 :=
  (.add cData29143 cData29145)

def cData29147 : TypedTerm cData28883 cData4 :=
  (.star cData29061)

def cData29148 : TypedTerm cData28883 cData4 :=
  (.mul cData29059 cData29147)

def cData29149 : TypedTerm cData28883 cData4 :=
  (.mul cData29061 cData29060)

def cData29150 : TypedTerm cData28883 cData4 :=
  (.neg cData29149)

def cData29151 : TypedTerm cData28883 cData4 :=
  (.add cData29148 cData29150)

def cData29152 : TypedTerm cData28883 cData4 :=
  (.add cData29146 cData29151)

def cData29153 : TypedTerm cData28883 cData4 :=
  (.add cData29146 cData29152)

def cData29154 : TypedTerm cData28883 cData4 :=
  (.mul cData29153 cData29054)

def cData29155 : TypedTerm cData28883 cData4 :=
  (.mul cData29054 cData29147)

def cData29156 : TypedTerm cData28883 cData4 :=
  (.mul cData29057 cData29060)

def cData29157 : TypedTerm cData28883 cData4 :=
  (.neg cData29156)

def cData29158 : TypedTerm cData28883 cData4 :=
  (.add cData29155 cData29157)

def cData29159 : TypedTerm cData28883 cData4 :=
  (.mul cData29158 cData29059)

def cData29160 : TypedTerm cData28883 cData4 :=
  (.add cData29154 cData29159)

def cData29161 : TypedTerm cData28883 cData4 :=
  (.mul cData29059 cData29142)

def cData29162 : TypedTerm cData28883 cData4 :=
  (.mul cData29061 cData29055)

def cData29163 : TypedTerm cData28883 cData4 :=
  (.neg cData29162)

def cData29164 : TypedTerm cData28883 cData4 :=
  (.add cData29161 cData29163)

def cData29165 : TypedTerm cData28883 cData4 :=
  (.mul cData29164 cData29054)

def cData29166 : TypedTerm cData28883 cData4 :=
  (.add cData29151 cData29152)

def cData29167 : TypedTerm cData28883 cData4 :=
  (.mul cData29166 cData29059)

def cData29168 : TypedTerm cData28883 cData4 :=
  (.add cData29165 cData29167)

def cData29169 : TypedTerm cData28883 cData5 :=
  (.pair cData29160 cData29168)

def cData29170 : TypedFormula cData28883 :=
  (.eq cData29141 cData29169)

def cData29171 : List Ty :=
  [cData8, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29172 : List Ty :=
  [cData16, cData8, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29173 : TypedTerm cData29172 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData29174 : TypedTerm cData29172 cData11 :=
  (.snd cData29173)

def cData29175 : TypedTerm cData29172 cData10 :=
  (.snd cData29174)

def cData29176 : TypedTerm cData29172 cData9 :=
  (.snd cData29175)

def cData29177 : TypedTerm cData29172 cData8 :=
  (.bound (.succ .zero))

def cData29178 : TypedTerm cData29172 cData6 :=
  (.app cData29176 cData29177)

def cData29179 : List Ty :=
  [cData5, cData16, cData8, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29180 : TypedTerm cData29179 cData16 :=
  (.bound (.succ .zero))

def cData29181 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29182 : TypedTerm cData29181 cData15 :=
  (.bound .zero)

def cData29183 : TypedTerm cData29181 cData4 :=
  (.fst cData29182)

def cData29184 : TypedTerm cData29181 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData29185 : TypedTerm cData29181 cData4 :=
  .one

def cData29186 : TypedTerm cData29181 cData5 :=
  (.bound (.succ .zero))

def cData29187 : TypedTerm cData29181 cData4 :=
  (.fst cData29186)

def cData29188 : TypedTerm cData29181 cData5 :=
  (.snd cData29182)

def cData29189 : TypedTerm cData29181 cData4 :=
  (.fst cData29188)

def cData29190 : TypedTerm cData29181 cData4 :=
  (.star cData29189)

def cData29191 : TypedTerm cData29181 cData4 :=
  (.mul cData29187 cData29190)

def cData29192 : TypedTerm cData29181 cData4 :=
  (.snd cData29186)

def cData29193 : TypedTerm cData29181 cData4 :=
  (.snd cData29188)

def cData29194 : TypedTerm cData29181 cData4 :=
  (.star cData29193)

def cData29195 : TypedTerm cData29181 cData4 :=
  (.mul cData29192 cData29194)

def cData29196 : TypedTerm cData29181 cData4 :=
  (.add cData29191 cData29195)

def cData29197 : TypedTerm cData29181 cData4 :=
  (.add cData29185 cData29196)

def cData29198 : TypedTerm cData29181 cData4 :=
  (.mul cData29197 cData29197)

def cData29199 : TypedTerm cData29181 cData4 :=
  (.mul cData29198 cData29197)

def cData29200 : TypedTerm cData29181 cData4 :=
  (.neg cData29196)

def cData29201 : TypedTerm cData29181 cData4 :=
  (.add cData29185 cData29200)

def cData29202 : TypedTerm cData29181 cData4 :=
  (.mul cData29201 cData29201)

def cData29203 : TypedTerm cData29181 cData4 :=
  (.mul cData29202 cData29201)

def cData29204 : TypedTerm cData29181 cData4 :=
  (.inv cData29203)

def cData29205 : TypedTerm cData29181 cData4 :=
  (.ite cData29184 cData29199 cData29204)

def cData29206 : TypedTerm cData29181 cData4 :=
  (.mul cData29183 cData29205)

def cData29207 : TypedTerm cData29179 cData4 :=
  (.sum cData29180 cData29206)

def cData29208 : TypedTerm cData29172 cData6 :=
  (.lam cData29207)

def cData29209 : TypedFormula cData29172 :=
  (.eq cData29178 cData29208)

def cData29210 : TypedTerm cData29172 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29211 : TypedTerm cData29172 cData12 :=
  (.snd cData29210)

def cData29212 : TypedTerm cData29172 cData11 :=
  (.snd cData29211)

def cData29213 : TypedTerm cData29172 cData10 :=
  (.snd cData29212)

def cData29214 : TypedTerm cData29172 cData9 :=
  (.snd cData29213)

def cData29215 : TypedTerm cData29172 cData6 :=
  (.app cData29214 cData29177)

def cData29216 : TypedTerm cData29181 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData29217 : TypedTerm cData29181 cData11 :=
  (.snd cData29216)

def cData29218 : TypedTerm cData29181 cData10 :=
  (.snd cData29217)

def cData29219 : TypedTerm cData29181 cData5 :=
  (.fst cData29218)

def cData29220 : TypedTerm cData29181 cData4 :=
  (.fst cData29219)

def cData29221 : TypedTerm cData29181 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData29222 : TypedTerm cData29181 cData4 :=
  (.fst cData29221)

def cData29223 : TypedTerm cData29181 cData4 :=
  (.star cData29222)

def cData29224 : TypedTerm cData29181 cData4 :=
  (.mul cData29220 cData29223)

def cData29225 : TypedTerm cData29181 cData4 :=
  (.star cData29220)

def cData29226 : TypedTerm cData29181 cData4 :=
  (.mul cData29222 cData29225)

def cData29227 : TypedTerm cData29181 cData4 :=
  (.neg cData29226)

def cData29228 : TypedTerm cData29181 cData4 :=
  (.add cData29224 cData29227)

def cData29229 : TypedTerm cData29181 cData4 :=
  (.snd cData29219)

def cData29230 : TypedTerm cData29181 cData4 :=
  (.snd cData29221)

def cData29231 : TypedTerm cData29181 cData4 :=
  (.star cData29230)

def cData29232 : TypedTerm cData29181 cData4 :=
  (.mul cData29229 cData29231)

def cData29233 : TypedTerm cData29181 cData4 :=
  (.star cData29229)

def cData29234 : TypedTerm cData29181 cData4 :=
  (.mul cData29230 cData29233)

def cData29235 : TypedTerm cData29181 cData4 :=
  (.neg cData29234)

def cData29236 : TypedTerm cData29181 cData4 :=
  (.add cData29232 cData29235)

def cData29237 : TypedTerm cData29181 cData4 :=
  (.add cData29228 cData29236)

def cData29238 : TypedTerm cData29181 cData4 :=
  (.add cData29228 cData29237)

def cData29239 : TypedTerm cData29181 cData4 :=
  (.mul cData29238 cData29189)

def cData29240 : TypedTerm cData29181 cData4 :=
  (.mul cData29220 cData29231)

def cData29241 : TypedTerm cData29181 cData4 :=
  (.mul cData29222 cData29233)

def cData29242 : TypedTerm cData29181 cData4 :=
  (.neg cData29241)

def cData29243 : TypedTerm cData29181 cData4 :=
  (.add cData29240 cData29242)

def cData29244 : TypedTerm cData29181 cData4 :=
  (.mul cData29243 cData29193)

def cData29245 : TypedTerm cData29181 cData4 :=
  (.add cData29239 cData29244)

def cData29246 : TypedTerm cData29181 cData4 :=
  (.mul cData29229 cData29223)

def cData29247 : TypedTerm cData29181 cData4 :=
  (.mul cData29230 cData29225)

def cData29248 : TypedTerm cData29181 cData4 :=
  (.neg cData29247)

def cData29249 : TypedTerm cData29181 cData4 :=
  (.add cData29246 cData29248)

def cData29250 : TypedTerm cData29181 cData4 :=
  (.mul cData29249 cData29189)

def cData29251 : TypedTerm cData29181 cData4 :=
  (.add cData29236 cData29237)

def cData29252 : TypedTerm cData29181 cData4 :=
  (.mul cData29251 cData29193)

def cData29253 : TypedTerm cData29181 cData4 :=
  (.add cData29250 cData29252)

def cData29254 : TypedTerm cData29181 cData5 :=
  (.pair cData29245 cData29253)

def cData29255 : TypedTerm cData29181 cData4 :=
  (.fst cData29254)

def cData29256 : TypedTerm cData29181 cData4 :=
  (.star cData29255)

def cData29257 : TypedTerm cData29181 cData4 :=
  (.mul cData29187 cData29256)

def cData29258 : TypedTerm cData29181 cData4 :=
  (.snd cData29254)

def cData29259 : TypedTerm cData29181 cData4 :=
  (.star cData29258)

def cData29260 : TypedTerm cData29181 cData4 :=
  (.mul cData29192 cData29259)

def cData29261 : TypedTerm cData29181 cData4 :=
  (.add cData29257 cData29260)

def cData29262 : TypedTerm cData29181 cData4 :=
  (.add cData29185 cData29261)

def cData29263 : TypedTerm cData29181 cData4 :=
  (.mul cData29262 cData29262)

def cData29264 : TypedTerm cData29181 cData4 :=
  (.mul cData29263 cData29262)

def cData29265 : TypedTerm cData29181 cData4 :=
  (.neg cData29261)

def cData29266 : TypedTerm cData29181 cData4 :=
  (.add cData29185 cData29265)

def cData29267 : TypedTerm cData29181 cData4 :=
  (.mul cData29266 cData29266)

def cData29268 : TypedTerm cData29181 cData4 :=
  (.mul cData29267 cData29266)

def cData29269 : TypedTerm cData29181 cData4 :=
  (.inv cData29268)

def cData29270 : TypedTerm cData29181 cData4 :=
  (.ite cData29184 cData29264 cData29269)

def cData29271 : TypedTerm cData29181 cData4 :=
  (.mul cData29183 cData29270)

def cData29272 : TypedTerm cData29179 cData4 :=
  (.sum cData29180 cData29271)

def cData29273 : TypedTerm cData29172 cData6 :=
  (.lam cData29272)

def cData29274 : TypedFormula cData29172 :=
  (.eq cData29215 cData29273)

def cData29275 : TypedFormula cData29172 :=
  (.imp cData29209 cData29274)

def cData29276 : TypedFormula cData29171 :=
  (.all cData16 cData29275)

def cData29277 : TypedFormula cData28883 :=
  (.all cData8 cData29276)

def cData29278 : TypedFormula cData28883 :=
  (.conj cData29170 cData29277)

def cData29279 : TypedFormula cData28883 :=
  (.conj cData29139 cData29278)

def cData29280 : TypedFormula cData28883 :=
  (.conj cData29136 cData29279)

def cData29281 : TypedFormula cData28883 :=
  (.conj cData29133 cData29280)

def cData29282 : TypedFormula cData28883 :=
  (.conj cData29072 cData29281)

def cData29283 : TypedFormula cData28794 :=
  (.ex cData5 cData29282)

def cData29284 : TypedFormula cData28794 :=
  (.conj cData29049 cData29283)

def cData29285 : TypedFormula cData28794 :=
  (.conj cData29025 cData29284)

def cData29286 : TypedTerm cData28794 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData29287 : TypedTerm cData28794 cData4 :=
  (.fst cData29286)

def cData29288 : TypedTerm cData28794 cData4 :=
  (.mul cData29041 cData29287)

def cData29289 : TypedTerm cData28794 cData4 :=
  (.snd cData29286)

def cData29290 : TypedTerm cData28794 cData4 :=
  (.mul cData29044 cData29289)

def cData29291 : TypedTerm cData28794 cData4 :=
  (.add cData29288 cData29290)

def cData29292 : TypedFormula cData28794 :=
  (.eq cData29291 cData28925)

def cData29293 : TypedTerm cData28794 cData4 :=
  (.mul cData29040 cData29289)

def cData29294 : TypedTerm cData28794 cData4 :=
  (.mul cData29043 cData29287)

def cData29295 : TypedTerm cData28794 cData4 :=
  (.neg cData29294)

def cData29296 : TypedTerm cData28794 cData4 :=
  (.add cData29293 cData29295)

def cData29297 : TypedFormula cData28794 :=
  (.eq cData29296 cData29034)

def cData29298 : TypedFormula cData28794 :=
  (.conj cData29292 cData29297)

def cData29299 : TypedTerm cData28883 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29300 : TypedFormula cData28883 :=
  (.eq cData29056 cData29299)

def cData29301 : TypedFormula cData28883 :=
  (.imp cData29072 cData29300)

def cData29302 : TypedFormula cData28794 :=
  (.all cData5 cData29301)

def cData29303 : TypedFormula cData28794 :=
  (.conj cData29298 cData29302)

def cData29304 : TypedTerm cData28972 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData29305 : TypedTerm cData28972 cData11 :=
  (.snd cData29304)

def cData29306 : TypedTerm cData28972 cData10 :=
  (.snd cData29305)

def cData29307 : TypedTerm cData28972 cData9 :=
  (.snd cData29306)

def cData29308 : TypedTerm cData28972 cData6 :=
  (.app cData29307 cData28977)

def cData29309 : TypedFormula cData28972 :=
  (.eq cData29308 cData29022)

def cData29310 : TypedFormula cData28971 :=
  (.ex cData16 cData29309)

def cData29311 : TypedFormula cData28794 :=
  (.all cData8 cData29310)

def cData29312 : TypedFormula cData28794 :=
  (.conj cData29311 cData29049)

def cData29313 : List (TypedFormula cData28794) :=
  [cData28913, cData28933, cData28970, cData29011, cData29285, cData29303, cData29312]

def cData29314 : TypedTerm cData28795 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData29315 : TypedTerm cData28795 cData11 :=
  (.snd cData29314)

def cData29316 : TypedTerm cData28795 cData10 :=
  (.snd cData29315)

def cData29317 : TypedTerm cData28795 cData9 :=
  (.snd cData29316)

def cData29318 : TypedTerm cData28795 cData8 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData29319 : TypedTerm cData28795 cData6 :=
  (.app cData29317 cData29318)

def cData29320 : List Ty :=
  [cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29321 : TypedTerm cData29320 cData16 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData29322 : List Ty :=
  [cData15, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29323 : TypedTerm cData29322 cData15 :=
  (.bound .zero)

def cData29324 : TypedTerm cData29322 cData4 :=
  (.fst cData29323)

def cData29325 : TypedTerm cData29322 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29326 : TypedTerm cData29322 cData4 :=
  .one

def cData29327 : TypedTerm cData29322 cData5 :=
  (.bound (.succ .zero))

def cData29328 : TypedTerm cData29322 cData4 :=
  (.fst cData29327)

def cData29329 : TypedTerm cData29322 cData5 :=
  (.snd cData29323)

def cData29330 : TypedTerm cData29322 cData4 :=
  (.fst cData29329)

def cData29331 : TypedTerm cData29322 cData4 :=
  (.star cData29330)

def cData29332 : TypedTerm cData29322 cData4 :=
  (.mul cData29328 cData29331)

def cData29333 : TypedTerm cData29322 cData4 :=
  (.snd cData29327)

def cData29334 : TypedTerm cData29322 cData4 :=
  (.snd cData29329)

def cData29335 : TypedTerm cData29322 cData4 :=
  (.star cData29334)

def cData29336 : TypedTerm cData29322 cData4 :=
  (.mul cData29333 cData29335)

def cData29337 : TypedTerm cData29322 cData4 :=
  (.add cData29332 cData29336)

def cData29338 : TypedTerm cData29322 cData4 :=
  (.add cData29326 cData29337)

def cData29339 : TypedTerm cData29322 cData4 :=
  (.mul cData29338 cData29338)

def cData29340 : TypedTerm cData29322 cData4 :=
  (.mul cData29339 cData29338)

def cData29341 : TypedTerm cData29322 cData4 :=
  (.neg cData29337)

def cData29342 : TypedTerm cData29322 cData4 :=
  (.add cData29326 cData29341)

def cData29343 : TypedTerm cData29322 cData4 :=
  (.mul cData29342 cData29342)

def cData29344 : TypedTerm cData29322 cData4 :=
  (.mul cData29343 cData29342)

def cData29345 : TypedTerm cData29322 cData4 :=
  (.inv cData29344)

def cData29346 : TypedTerm cData29322 cData4 :=
  (.ite cData29325 cData29340 cData29345)

def cData29347 : TypedTerm cData29322 cData4 :=
  (.mul cData29324 cData29346)

def cData29348 : TypedTerm cData29320 cData4 :=
  (.sum cData29321 cData29347)

def cData29349 : TypedTerm cData28795 cData6 :=
  (.lam cData29348)

def cData29350 : TypedFormula cData28795 :=
  (.eq cData29319 cData29349)

def cData29351 : TypedTerm cData28795 cData5 :=
  (.fst cData29316)

def cData29352 : TypedTerm cData28795 cData4 :=
  (.fst cData29351)

def cData29353 : TypedTerm cData28795 cData4 :=
  (.star cData29352)

def cData29354 : TypedTerm cData28795 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData29355 : TypedTerm cData28795 cData4 :=
  (.fst cData29354)

def cData29356 : TypedTerm cData28795 cData4 :=
  (.mul cData29353 cData29355)

def cData29357 : TypedTerm cData28795 cData4 :=
  (.snd cData29351)

def cData29358 : TypedTerm cData28795 cData4 :=
  (.star cData29357)

def cData29359 : TypedTerm cData28795 cData4 :=
  (.snd cData29354)

def cData29360 : TypedTerm cData28795 cData4 :=
  (.mul cData29358 cData29359)

def cData29361 : TypedTerm cData28795 cData4 :=
  (.add cData29356 cData29360)

def cData29362 : TypedTerm cData28795 cData4 :=
  .zero

def cData29363 : TypedFormula cData28795 :=
  (.eq cData29361 cData29362)

def cData29364 : TypedTerm cData28795 cData4 :=
  (.mul cData29352 cData29359)

def cData29365 : TypedTerm cData28795 cData4 :=
  (.mul cData29357 cData29355)

def cData29366 : TypedTerm cData28795 cData4 :=
  (.neg cData29365)

def cData29367 : TypedTerm cData28795 cData4 :=
  (.add cData29364 cData29366)

def cData29368 : TypedTerm cData28795 cData4 :=
  (.fst cData29315)

def cData29369 : TypedFormula cData28795 :=
  (.eq cData29367 cData29368)

def cData29370 : TypedFormula cData28795 :=
  (.conj cData29363 cData29369)

def cData29371 : TypedTerm cData28795 cData7 :=
  (.fst cData29314)

def cData29372 : List Ty :=
  [cData5, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29373 : TypedTerm cData29372 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29374 : TypedTerm cData29372 cData4 :=
  .one

def cData29375 : TypedTerm cData29372 cData5 :=
  (.bound (.succ .zero))

def cData29376 : TypedTerm cData29372 cData4 :=
  (.fst cData29375)

def cData29377 : TypedTerm cData29372 cData5 :=
  (.bound .zero)

def cData29378 : TypedTerm cData29372 cData4 :=
  (.fst cData29377)

def cData29379 : TypedTerm cData29372 cData4 :=
  (.star cData29378)

def cData29380 : TypedTerm cData29372 cData4 :=
  (.mul cData29376 cData29379)

def cData29381 : TypedTerm cData29372 cData4 :=
  (.snd cData29375)

def cData29382 : TypedTerm cData29372 cData4 :=
  (.snd cData29377)

def cData29383 : TypedTerm cData29372 cData4 :=
  (.star cData29382)

def cData29384 : TypedTerm cData29372 cData4 :=
  (.mul cData29381 cData29383)

def cData29385 : TypedTerm cData29372 cData4 :=
  (.add cData29380 cData29384)

def cData29386 : TypedTerm cData29372 cData4 :=
  (.add cData29374 cData29385)

def cData29387 : TypedTerm cData29372 cData4 :=
  (.mul cData29386 cData29386)

def cData29388 : TypedTerm cData29372 cData4 :=
  (.mul cData29387 cData29386)

def cData29389 : TypedTerm cData29372 cData4 :=
  (.neg cData29385)

def cData29390 : TypedTerm cData29372 cData4 :=
  (.add cData29374 cData29389)

def cData29391 : TypedTerm cData29372 cData4 :=
  (.mul cData29390 cData29390)

def cData29392 : TypedTerm cData29372 cData4 :=
  (.mul cData29391 cData29390)

def cData29393 : TypedTerm cData29372 cData4 :=
  (.inv cData29392)

def cData29394 : TypedTerm cData29372 cData4 :=
  (.ite cData29373 cData29388 cData29393)

def cData29395 : TypedTerm cData29320 cData6 :=
  (.lam cData29394)

def cData29396 : TypedTerm cData28795 cData7 :=
  (.lam cData29395)

def cData29397 : TypedFormula cData28795 :=
  (.eq cData29371 cData29396)

def cData29398 : TypedTerm cData28795 cData4 :=
  (.star cData29368)

def cData29399 : TypedTerm cData28795 cData4 :=
  (.mul cData29398 cData29368)

def cData29400 : TypedTerm cData28795 cData4 :=
  .one

def cData29401 : TypedFormula cData28795 :=
  (.eq cData29399 cData29400)

def cData29402 : TypedTerm cData28795 cData4 :=
  (.mul cData29353 cData29352)

def cData29403 : TypedTerm cData28795 cData4 :=
  (.mul cData29358 cData29357)

def cData29404 : TypedTerm cData28795 cData4 :=
  (.add cData29402 cData29403)

def cData29405 : TypedFormula cData28795 :=
  (.eq cData29404 cData29400)

def cData29406 : TypedFormula cData28795 :=
  (.conj cData29401 cData29405)

def cData29407 : TypedFormula cData28795 :=
  (.conj cData29397 cData29406)

def cData29408 : List Ty :=
  [cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29409 : List Ty :=
  [cData16, cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29410 : TypedTerm cData29409 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData29411 : TypedTerm cData29409 cData11 :=
  (.snd cData29410)

def cData29412 : TypedTerm cData29409 cData10 :=
  (.snd cData29411)

def cData29413 : TypedTerm cData29409 cData9 :=
  (.snd cData29412)

def cData29414 : TypedTerm cData29409 cData8 :=
  (.bound (.succ .zero))

def cData29415 : TypedTerm cData29409 cData6 :=
  (.app cData29413 cData29414)

def cData29416 : List Ty :=
  [cData5, cData16, cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29417 : TypedTerm cData29416 cData16 :=
  (.bound (.succ .zero))

def cData29418 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29419 : TypedTerm cData29418 cData15 :=
  (.bound .zero)

def cData29420 : TypedTerm cData29418 cData4 :=
  (.fst cData29419)

def cData29421 : TypedTerm cData29418 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData29422 : TypedTerm cData29418 cData4 :=
  .one

def cData29423 : TypedTerm cData29418 cData5 :=
  (.bound (.succ .zero))

def cData29424 : TypedTerm cData29418 cData4 :=
  (.fst cData29423)

def cData29425 : TypedTerm cData29418 cData5 :=
  (.snd cData29419)

def cData29426 : TypedTerm cData29418 cData4 :=
  (.fst cData29425)

def cData29427 : TypedTerm cData29418 cData4 :=
  (.star cData29426)

def cData29428 : TypedTerm cData29418 cData4 :=
  (.mul cData29424 cData29427)

def cData29429 : TypedTerm cData29418 cData4 :=
  (.snd cData29423)

def cData29430 : TypedTerm cData29418 cData4 :=
  (.snd cData29425)

def cData29431 : TypedTerm cData29418 cData4 :=
  (.star cData29430)

def cData29432 : TypedTerm cData29418 cData4 :=
  (.mul cData29429 cData29431)

def cData29433 : TypedTerm cData29418 cData4 :=
  (.add cData29428 cData29432)

def cData29434 : TypedTerm cData29418 cData4 :=
  (.add cData29422 cData29433)

def cData29435 : TypedTerm cData29418 cData4 :=
  (.mul cData29434 cData29434)

def cData29436 : TypedTerm cData29418 cData4 :=
  (.mul cData29435 cData29434)

def cData29437 : TypedTerm cData29418 cData4 :=
  (.neg cData29433)

def cData29438 : TypedTerm cData29418 cData4 :=
  (.add cData29422 cData29437)

def cData29439 : TypedTerm cData29418 cData4 :=
  (.mul cData29438 cData29438)

def cData29440 : TypedTerm cData29418 cData4 :=
  (.mul cData29439 cData29438)

def cData29441 : TypedTerm cData29418 cData4 :=
  (.inv cData29440)

def cData29442 : TypedTerm cData29418 cData4 :=
  (.ite cData29421 cData29436 cData29441)

def cData29443 : TypedTerm cData29418 cData4 :=
  (.mul cData29420 cData29442)

def cData29444 : TypedTerm cData29416 cData4 :=
  (.sum cData29417 cData29443)

def cData29445 : TypedTerm cData29409 cData6 :=
  (.lam cData29444)

def cData29446 : TypedFormula cData29409 :=
  (.eq cData29415 cData29445)

def cData29447 : TypedFormula cData29408 :=
  (.ex cData16 cData29446)

def cData29448 : TypedFormula cData28795 :=
  (.all cData8 cData29447)

def cData29449 : TypedTerm cData29409 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29450 : TypedTerm cData29409 cData12 :=
  (.snd cData29449)

def cData29451 : TypedTerm cData29409 cData11 :=
  (.snd cData29450)

def cData29452 : TypedTerm cData29409 cData10 :=
  (.snd cData29451)

def cData29453 : TypedTerm cData29409 cData9 :=
  (.snd cData29452)

def cData29454 : TypedTerm cData29409 cData6 :=
  (.app cData29453 cData29414)

def cData29455 : TypedTerm cData29418 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData29456 : TypedTerm cData29418 cData4 :=
  (.ite cData29455 cData29436 cData29441)

def cData29457 : TypedTerm cData29418 cData4 :=
  (.mul cData29420 cData29456)

def cData29458 : TypedTerm cData29416 cData4 :=
  (.sum cData29417 cData29457)

def cData29459 : TypedTerm cData29409 cData6 :=
  (.lam cData29458)

def cData29460 : TypedFormula cData29409 :=
  (.eq cData29454 cData29459)

def cData29461 : TypedFormula cData29408 :=
  (.ex cData16 cData29460)

def cData29462 : TypedFormula cData28795 :=
  (.all cData8 cData29461)

def cData29463 : TypedTerm cData28795 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29464 : TypedTerm cData28795 cData7 :=
  (.fst cData29463)

def cData29465 : TypedTerm cData29372 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData29466 : TypedTerm cData29372 cData4 :=
  (.ite cData29465 cData29388 cData29393)

def cData29467 : TypedTerm cData29320 cData6 :=
  (.lam cData29466)

def cData29468 : TypedTerm cData28795 cData7 :=
  (.lam cData29467)

def cData29469 : TypedFormula cData28795 :=
  (.eq cData29464 cData29468)

def cData29470 : TypedTerm cData28795 cData11 :=
  (.snd cData29463)

def cData29471 : TypedTerm cData28795 cData4 :=
  (.fst cData29470)

def cData29472 : TypedTerm cData28795 cData4 :=
  (.star cData29471)

def cData29473 : TypedTerm cData28795 cData4 :=
  (.mul cData29472 cData29471)

def cData29474 : TypedFormula cData28795 :=
  (.eq cData29473 cData29400)

def cData29475 : TypedTerm cData28795 cData10 :=
  (.snd cData29470)

def cData29476 : TypedTerm cData28795 cData5 :=
  (.fst cData29475)

def cData29477 : TypedTerm cData28795 cData4 :=
  (.fst cData29476)

def cData29478 : TypedTerm cData28795 cData4 :=
  (.star cData29477)

def cData29479 : TypedTerm cData28795 cData4 :=
  (.mul cData29478 cData29477)

def cData29480 : TypedTerm cData28795 cData4 :=
  (.snd cData29476)

def cData29481 : TypedTerm cData28795 cData4 :=
  (.star cData29480)

def cData29482 : TypedTerm cData28795 cData4 :=
  (.mul cData29481 cData29480)

def cData29483 : TypedTerm cData28795 cData4 :=
  (.add cData29479 cData29482)

def cData29484 : TypedFormula cData28795 :=
  (.eq cData29483 cData29400)

def cData29485 : TypedFormula cData28795 :=
  (.conj cData29474 cData29484)

def cData29486 : TypedFormula cData28795 :=
  (.conj cData29469 cData29485)

def cData29487 : TypedTerm cData29320 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData29488 : TypedTerm cData29320 cData11 :=
  (.snd cData29487)

def cData29489 : TypedTerm cData29320 cData10 :=
  (.snd cData29488)

def cData29490 : TypedTerm cData29320 cData5 :=
  (.fst cData29489)

def cData29491 : TypedTerm cData29320 cData4 :=
  (.fst cData29490)

def cData29492 : TypedTerm cData29320 cData4 :=
  (.star cData29491)

def cData29493 : TypedTerm cData29320 cData5 :=
  (.bound .zero)

def cData29494 : TypedTerm cData29320 cData4 :=
  (.fst cData29493)

def cData29495 : TypedTerm cData29320 cData4 :=
  (.mul cData29492 cData29494)

def cData29496 : TypedTerm cData29320 cData4 :=
  (.snd cData29490)

def cData29497 : TypedTerm cData29320 cData4 :=
  (.star cData29496)

def cData29498 : TypedTerm cData29320 cData4 :=
  (.snd cData29493)

def cData29499 : TypedTerm cData29320 cData4 :=
  (.mul cData29497 cData29498)

def cData29500 : TypedTerm cData29320 cData4 :=
  (.add cData29495 cData29499)

def cData29501 : TypedTerm cData29320 cData4 :=
  .zero

def cData29502 : TypedFormula cData29320 :=
  (.eq cData29500 cData29501)

def cData29503 : TypedTerm cData29320 cData4 :=
  (.mul cData29491 cData29498)

def cData29504 : TypedTerm cData29320 cData4 :=
  (.mul cData29496 cData29494)

def cData29505 : TypedTerm cData29320 cData4 :=
  (.neg cData29504)

def cData29506 : TypedTerm cData29320 cData4 :=
  (.add cData29503 cData29505)

def cData29507 : TypedTerm cData29320 cData4 :=
  (.fst cData29488)

def cData29508 : TypedFormula cData29320 :=
  (.eq cData29506 cData29507)

def cData29509 : TypedFormula cData29320 :=
  (.conj cData29502 cData29508)

def cData29510 : TypedTerm cData29320 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29511 : TypedTerm cData29320 cData7 :=
  (.fst cData29510)

def cData29512 : List Ty :=
  [cData5, cData5, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29513 : TypedTerm cData29512 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData29514 : TypedTerm cData29512 cData7 :=
  (.fst cData29513)

def cData29515 : TypedTerm cData29512 cData11 :=
  (.snd cData29513)

def cData29516 : TypedTerm cData29512 cData10 :=
  (.snd cData29515)

def cData29517 : TypedTerm cData29512 cData5 :=
  (.fst cData29516)

def cData29518 : TypedTerm cData29512 cData4 :=
  (.fst cData29517)

def cData29519 : TypedTerm cData29512 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData29520 : TypedTerm cData29512 cData4 :=
  (.fst cData29519)

def cData29521 : TypedTerm cData29512 cData4 :=
  (.star cData29520)

def cData29522 : TypedTerm cData29512 cData4 :=
  (.mul cData29518 cData29521)

def cData29523 : TypedTerm cData29512 cData4 :=
  (.star cData29518)

def cData29524 : TypedTerm cData29512 cData4 :=
  (.mul cData29520 cData29523)

def cData29525 : TypedTerm cData29512 cData4 :=
  (.neg cData29524)

def cData29526 : TypedTerm cData29512 cData4 :=
  (.add cData29522 cData29525)

def cData29527 : TypedTerm cData29512 cData4 :=
  (.snd cData29517)

def cData29528 : TypedTerm cData29512 cData4 :=
  (.snd cData29519)

def cData29529 : TypedTerm cData29512 cData4 :=
  (.star cData29528)

def cData29530 : TypedTerm cData29512 cData4 :=
  (.mul cData29527 cData29529)

def cData29531 : TypedTerm cData29512 cData4 :=
  (.star cData29527)

def cData29532 : TypedTerm cData29512 cData4 :=
  (.mul cData29528 cData29531)

def cData29533 : TypedTerm cData29512 cData4 :=
  (.neg cData29532)

def cData29534 : TypedTerm cData29512 cData4 :=
  (.add cData29530 cData29533)

def cData29535 : TypedTerm cData29512 cData4 :=
  (.add cData29526 cData29534)

def cData29536 : TypedTerm cData29512 cData4 :=
  (.add cData29526 cData29535)

def cData29537 : TypedTerm cData29512 cData5 :=
  (.bound (.succ .zero))

def cData29538 : TypedTerm cData29512 cData4 :=
  (.fst cData29537)

def cData29539 : TypedTerm cData29512 cData4 :=
  (.mul cData29536 cData29538)

def cData29540 : TypedTerm cData29512 cData4 :=
  (.mul cData29518 cData29529)

def cData29541 : TypedTerm cData29512 cData4 :=
  (.mul cData29520 cData29531)

def cData29542 : TypedTerm cData29512 cData4 :=
  (.neg cData29541)

def cData29543 : TypedTerm cData29512 cData4 :=
  (.add cData29540 cData29542)

def cData29544 : TypedTerm cData29512 cData4 :=
  (.snd cData29537)

def cData29545 : TypedTerm cData29512 cData4 :=
  (.mul cData29543 cData29544)

def cData29546 : TypedTerm cData29512 cData4 :=
  (.add cData29539 cData29545)

def cData29547 : TypedTerm cData29512 cData4 :=
  (.mul cData29527 cData29521)

def cData29548 : TypedTerm cData29512 cData4 :=
  (.mul cData29528 cData29523)

def cData29549 : TypedTerm cData29512 cData4 :=
  (.neg cData29548)

def cData29550 : TypedTerm cData29512 cData4 :=
  (.add cData29547 cData29549)

def cData29551 : TypedTerm cData29512 cData4 :=
  (.mul cData29550 cData29538)

def cData29552 : TypedTerm cData29512 cData4 :=
  (.add cData29534 cData29535)

def cData29553 : TypedTerm cData29512 cData4 :=
  (.mul cData29552 cData29544)

def cData29554 : TypedTerm cData29512 cData4 :=
  (.add cData29551 cData29553)

def cData29555 : TypedTerm cData29512 cData5 :=
  (.pair cData29546 cData29554)

def cData29556 : TypedTerm cData29512 cData6 :=
  (.app cData29514 cData29555)

def cData29557 : TypedTerm cData29512 cData5 :=
  (.bound .zero)

def cData29558 : TypedTerm cData29512 cData4 :=
  (.fst cData29557)

def cData29559 : TypedTerm cData29512 cData4 :=
  (.mul cData29536 cData29558)

def cData29560 : TypedTerm cData29512 cData4 :=
  (.snd cData29557)

def cData29561 : TypedTerm cData29512 cData4 :=
  (.mul cData29543 cData29560)

def cData29562 : TypedTerm cData29512 cData4 :=
  (.add cData29559 cData29561)

def cData29563 : TypedTerm cData29512 cData4 :=
  (.mul cData29550 cData29558)

def cData29564 : TypedTerm cData29512 cData4 :=
  (.mul cData29552 cData29560)

def cData29565 : TypedTerm cData29512 cData4 :=
  (.add cData29563 cData29564)

def cData29566 : TypedTerm cData29512 cData5 :=
  (.pair cData29562 cData29565)

def cData29567 : TypedTerm cData29512 cData4 :=
  (.app cData29556 cData29566)

def cData29568 : TypedTerm cData29372 cData6 :=
  (.lam cData29567)

def cData29569 : TypedTerm cData29320 cData7 :=
  (.lam cData29568)

def cData29570 : TypedFormula cData29320 :=
  (.eq cData29511 cData29569)

def cData29571 : TypedTerm cData29320 cData12 :=
  (.snd cData29510)

def cData29572 : TypedTerm cData29320 cData7 :=
  (.fst cData29571)

def cData29573 : TypedFormula cData29320 :=
  (.eq cData29572 cData29511)

def cData29574 : TypedTerm cData29320 cData11 :=
  (.snd cData29571)

def cData29575 : TypedTerm cData29320 cData4 :=
  (.fst cData29574)

def cData29576 : TypedFormula cData29320 :=
  (.eq cData29575 cData29507)

def cData29577 : TypedTerm cData29320 cData10 :=
  (.snd cData29574)

def cData29578 : TypedTerm cData29320 cData5 :=
  (.fst cData29577)

def cData29579 : TypedTerm cData29320 cData4 :=
  (.star cData29494)

def cData29580 : TypedTerm cData29320 cData4 :=
  (.mul cData29491 cData29579)

def cData29581 : TypedTerm cData29320 cData4 :=
  (.mul cData29494 cData29492)

def cData29582 : TypedTerm cData29320 cData4 :=
  (.neg cData29581)

def cData29583 : TypedTerm cData29320 cData4 :=
  (.add cData29580 cData29582)

def cData29584 : TypedTerm cData29320 cData4 :=
  (.star cData29498)

def cData29585 : TypedTerm cData29320 cData4 :=
  (.mul cData29496 cData29584)

def cData29586 : TypedTerm cData29320 cData4 :=
  (.mul cData29498 cData29497)

def cData29587 : TypedTerm cData29320 cData4 :=
  (.neg cData29586)

def cData29588 : TypedTerm cData29320 cData4 :=
  (.add cData29585 cData29587)

def cData29589 : TypedTerm cData29320 cData4 :=
  (.add cData29583 cData29588)

def cData29590 : TypedTerm cData29320 cData4 :=
  (.add cData29583 cData29589)

def cData29591 : TypedTerm cData29320 cData4 :=
  (.mul cData29590 cData29491)

def cData29592 : TypedTerm cData29320 cData4 :=
  (.mul cData29491 cData29584)

def cData29593 : TypedTerm cData29320 cData4 :=
  (.mul cData29494 cData29497)

def cData29594 : TypedTerm cData29320 cData4 :=
  (.neg cData29593)

def cData29595 : TypedTerm cData29320 cData4 :=
  (.add cData29592 cData29594)

def cData29596 : TypedTerm cData29320 cData4 :=
  (.mul cData29595 cData29496)

def cData29597 : TypedTerm cData29320 cData4 :=
  (.add cData29591 cData29596)

def cData29598 : TypedTerm cData29320 cData4 :=
  (.mul cData29496 cData29579)

def cData29599 : TypedTerm cData29320 cData4 :=
  (.mul cData29498 cData29492)

def cData29600 : TypedTerm cData29320 cData4 :=
  (.neg cData29599)

def cData29601 : TypedTerm cData29320 cData4 :=
  (.add cData29598 cData29600)

def cData29602 : TypedTerm cData29320 cData4 :=
  (.mul cData29601 cData29491)

def cData29603 : TypedTerm cData29320 cData4 :=
  (.add cData29588 cData29589)

def cData29604 : TypedTerm cData29320 cData4 :=
  (.mul cData29603 cData29496)

def cData29605 : TypedTerm cData29320 cData4 :=
  (.add cData29602 cData29604)

def cData29606 : TypedTerm cData29320 cData5 :=
  (.pair cData29597 cData29605)

def cData29607 : TypedFormula cData29320 :=
  (.eq cData29578 cData29606)

def cData29608 : List Ty :=
  [cData8, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29609 : List Ty :=
  [cData16, cData8, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29610 : TypedTerm cData29609 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData29611 : TypedTerm cData29609 cData11 :=
  (.snd cData29610)

def cData29612 : TypedTerm cData29609 cData10 :=
  (.snd cData29611)

def cData29613 : TypedTerm cData29609 cData9 :=
  (.snd cData29612)

def cData29614 : TypedTerm cData29609 cData8 :=
  (.bound (.succ .zero))

def cData29615 : TypedTerm cData29609 cData6 :=
  (.app cData29613 cData29614)

def cData29616 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29617 : TypedTerm cData29616 cData16 :=
  (.bound (.succ .zero))

def cData29618 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29619 : TypedTerm cData29618 cData15 :=
  (.bound .zero)

def cData29620 : TypedTerm cData29618 cData4 :=
  (.fst cData29619)

def cData29621 : TypedTerm cData29618 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData29622 : TypedTerm cData29618 cData4 :=
  .one

def cData29623 : TypedTerm cData29618 cData5 :=
  (.bound (.succ .zero))

def cData29624 : TypedTerm cData29618 cData4 :=
  (.fst cData29623)

def cData29625 : TypedTerm cData29618 cData5 :=
  (.snd cData29619)

def cData29626 : TypedTerm cData29618 cData4 :=
  (.fst cData29625)

def cData29627 : TypedTerm cData29618 cData4 :=
  (.star cData29626)

def cData29628 : TypedTerm cData29618 cData4 :=
  (.mul cData29624 cData29627)

def cData29629 : TypedTerm cData29618 cData4 :=
  (.snd cData29623)

def cData29630 : TypedTerm cData29618 cData4 :=
  (.snd cData29625)

def cData29631 : TypedTerm cData29618 cData4 :=
  (.star cData29630)

def cData29632 : TypedTerm cData29618 cData4 :=
  (.mul cData29629 cData29631)

def cData29633 : TypedTerm cData29618 cData4 :=
  (.add cData29628 cData29632)

def cData29634 : TypedTerm cData29618 cData4 :=
  (.add cData29622 cData29633)

def cData29635 : TypedTerm cData29618 cData4 :=
  (.mul cData29634 cData29634)

def cData29636 : TypedTerm cData29618 cData4 :=
  (.mul cData29635 cData29634)

def cData29637 : TypedTerm cData29618 cData4 :=
  (.neg cData29633)

def cData29638 : TypedTerm cData29618 cData4 :=
  (.add cData29622 cData29637)

def cData29639 : TypedTerm cData29618 cData4 :=
  (.mul cData29638 cData29638)

def cData29640 : TypedTerm cData29618 cData4 :=
  (.mul cData29639 cData29638)

def cData29641 : TypedTerm cData29618 cData4 :=
  (.inv cData29640)

def cData29642 : TypedTerm cData29618 cData4 :=
  (.ite cData29621 cData29636 cData29641)

def cData29643 : TypedTerm cData29618 cData4 :=
  (.mul cData29620 cData29642)

def cData29644 : TypedTerm cData29616 cData4 :=
  (.sum cData29617 cData29643)

def cData29645 : TypedTerm cData29609 cData6 :=
  (.lam cData29644)

def cData29646 : TypedFormula cData29609 :=
  (.eq cData29615 cData29645)

def cData29647 : TypedTerm cData29609 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData29648 : TypedTerm cData29609 cData12 :=
  (.snd cData29647)

def cData29649 : TypedTerm cData29609 cData11 :=
  (.snd cData29648)

def cData29650 : TypedTerm cData29609 cData10 :=
  (.snd cData29649)

def cData29651 : TypedTerm cData29609 cData9 :=
  (.snd cData29650)

def cData29652 : TypedTerm cData29609 cData6 :=
  (.app cData29651 cData29614)

def cData29653 : TypedTerm cData29618 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData29654 : TypedTerm cData29618 cData11 :=
  (.snd cData29653)

def cData29655 : TypedTerm cData29618 cData10 :=
  (.snd cData29654)

def cData29656 : TypedTerm cData29618 cData5 :=
  (.fst cData29655)

def cData29657 : TypedTerm cData29618 cData4 :=
  (.fst cData29656)

def cData29658 : TypedTerm cData29618 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData29659 : TypedTerm cData29618 cData4 :=
  (.fst cData29658)

def cData29660 : TypedTerm cData29618 cData4 :=
  (.star cData29659)

def cData29661 : TypedTerm cData29618 cData4 :=
  (.mul cData29657 cData29660)

def cData29662 : TypedTerm cData29618 cData4 :=
  (.star cData29657)

def cData29663 : TypedTerm cData29618 cData4 :=
  (.mul cData29659 cData29662)

def cData29664 : TypedTerm cData29618 cData4 :=
  (.neg cData29663)

def cData29665 : TypedTerm cData29618 cData4 :=
  (.add cData29661 cData29664)

def cData29666 : TypedTerm cData29618 cData4 :=
  (.snd cData29656)

def cData29667 : TypedTerm cData29618 cData4 :=
  (.snd cData29658)

def cData29668 : TypedTerm cData29618 cData4 :=
  (.star cData29667)

def cData29669 : TypedTerm cData29618 cData4 :=
  (.mul cData29666 cData29668)

def cData29670 : TypedTerm cData29618 cData4 :=
  (.star cData29666)

def cData29671 : TypedTerm cData29618 cData4 :=
  (.mul cData29667 cData29670)

def cData29672 : TypedTerm cData29618 cData4 :=
  (.neg cData29671)

def cData29673 : TypedTerm cData29618 cData4 :=
  (.add cData29669 cData29672)

def cData29674 : TypedTerm cData29618 cData4 :=
  (.add cData29665 cData29673)

def cData29675 : TypedTerm cData29618 cData4 :=
  (.add cData29665 cData29674)

def cData29676 : TypedTerm cData29618 cData4 :=
  (.mul cData29675 cData29626)

def cData29677 : TypedTerm cData29618 cData4 :=
  (.mul cData29657 cData29668)

def cData29678 : TypedTerm cData29618 cData4 :=
  (.mul cData29659 cData29670)

def cData29679 : TypedTerm cData29618 cData4 :=
  (.neg cData29678)

def cData29680 : TypedTerm cData29618 cData4 :=
  (.add cData29677 cData29679)

def cData29681 : TypedTerm cData29618 cData4 :=
  (.mul cData29680 cData29630)

def cData29682 : TypedTerm cData29618 cData4 :=
  (.add cData29676 cData29681)

def cData29683 : TypedTerm cData29618 cData4 :=
  (.mul cData29666 cData29660)

def cData29684 : TypedTerm cData29618 cData4 :=
  (.mul cData29667 cData29662)

def cData29685 : TypedTerm cData29618 cData4 :=
  (.neg cData29684)

def cData29686 : TypedTerm cData29618 cData4 :=
  (.add cData29683 cData29685)

def cData29687 : TypedTerm cData29618 cData4 :=
  (.mul cData29686 cData29626)

def cData29688 : TypedTerm cData29618 cData4 :=
  (.add cData29673 cData29674)

def cData29689 : TypedTerm cData29618 cData4 :=
  (.mul cData29688 cData29630)

def cData29690 : TypedTerm cData29618 cData4 :=
  (.add cData29687 cData29689)

def cData29691 : TypedTerm cData29618 cData5 :=
  (.pair cData29682 cData29690)

def cData29692 : TypedTerm cData29618 cData4 :=
  (.fst cData29691)

def cData29693 : TypedTerm cData29618 cData4 :=
  (.star cData29692)

def cData29694 : TypedTerm cData29618 cData4 :=
  (.mul cData29624 cData29693)

def cData29695 : TypedTerm cData29618 cData4 :=
  (.snd cData29691)

def cData29696 : TypedTerm cData29618 cData4 :=
  (.star cData29695)

def cData29697 : TypedTerm cData29618 cData4 :=
  (.mul cData29629 cData29696)

def cData29698 : TypedTerm cData29618 cData4 :=
  (.add cData29694 cData29697)

def cData29699 : TypedTerm cData29618 cData4 :=
  (.add cData29622 cData29698)

def cData29700 : TypedTerm cData29618 cData4 :=
  (.mul cData29699 cData29699)

def cData29701 : TypedTerm cData29618 cData4 :=
  (.mul cData29700 cData29699)

def cData29702 : TypedTerm cData29618 cData4 :=
  (.neg cData29698)

def cData29703 : TypedTerm cData29618 cData4 :=
  (.add cData29622 cData29702)

def cData29704 : TypedTerm cData29618 cData4 :=
  (.mul cData29703 cData29703)

def cData29705 : TypedTerm cData29618 cData4 :=
  (.mul cData29704 cData29703)

def cData29706 : TypedTerm cData29618 cData4 :=
  (.inv cData29705)

def cData29707 : TypedTerm cData29618 cData4 :=
  (.ite cData29621 cData29701 cData29706)

def cData29708 : TypedTerm cData29618 cData4 :=
  (.mul cData29620 cData29707)

def cData29709 : TypedTerm cData29616 cData4 :=
  (.sum cData29617 cData29708)

def cData29710 : TypedTerm cData29609 cData6 :=
  (.lam cData29709)

def cData29711 : TypedFormula cData29609 :=
  (.eq cData29652 cData29710)

def cData29712 : TypedFormula cData29609 :=
  (.imp cData29646 cData29711)

def cData29713 : TypedFormula cData29608 :=
  (.all cData16 cData29712)

def cData29714 : TypedFormula cData29320 :=
  (.all cData8 cData29713)

def cData29715 : TypedFormula cData29320 :=
  (.conj cData29607 cData29714)

def cData29716 : TypedFormula cData29320 :=
  (.conj cData29576 cData29715)

def cData29717 : TypedFormula cData29320 :=
  (.conj cData29573 cData29716)

def cData29718 : TypedFormula cData29320 :=
  (.conj cData29570 cData29717)

def cData29719 : TypedFormula cData29320 :=
  (.conj cData29509 cData29718)

def cData29720 : TypedFormula cData28795 :=
  (.ex cData5 cData29719)

def cData29721 : TypedFormula cData28795 :=
  (.conj cData29486 cData29720)

def cData29722 : TypedFormula cData28795 :=
  (.conj cData29462 cData29721)

def cData29723 : TypedTerm cData28795 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29724 : TypedTerm cData28795 cData4 :=
  (.fst cData29723)

def cData29725 : TypedTerm cData28795 cData4 :=
  (.mul cData29478 cData29724)

def cData29726 : TypedTerm cData28795 cData4 :=
  (.snd cData29723)

def cData29727 : TypedTerm cData28795 cData4 :=
  (.mul cData29481 cData29726)

def cData29728 : TypedTerm cData28795 cData4 :=
  (.add cData29725 cData29727)

def cData29729 : TypedFormula cData28795 :=
  (.eq cData29728 cData29362)

def cData29730 : TypedTerm cData28795 cData4 :=
  (.mul cData29477 cData29726)

def cData29731 : TypedTerm cData28795 cData4 :=
  (.mul cData29480 cData29724)

def cData29732 : TypedTerm cData28795 cData4 :=
  (.neg cData29731)

def cData29733 : TypedTerm cData28795 cData4 :=
  (.add cData29730 cData29732)

def cData29734 : TypedFormula cData28795 :=
  (.eq cData29733 cData29471)

def cData29735 : TypedFormula cData28795 :=
  (.conj cData29729 cData29734)

def cData29736 : TypedTerm cData29320 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29737 : TypedFormula cData29320 :=
  (.eq cData29493 cData29736)

def cData29738 : TypedFormula cData29320 :=
  (.imp cData29509 cData29737)

def cData29739 : TypedFormula cData28795 :=
  (.all cData5 cData29738)

def cData29740 : TypedFormula cData28795 :=
  (.conj cData29735 cData29739)

def cData29741 : TypedTerm cData29409 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData29742 : TypedTerm cData29409 cData11 :=
  (.snd cData29741)

def cData29743 : TypedTerm cData29409 cData10 :=
  (.snd cData29742)

def cData29744 : TypedTerm cData29409 cData9 :=
  (.snd cData29743)

def cData29745 : TypedTerm cData29409 cData6 :=
  (.app cData29744 cData29414)

def cData29746 : TypedFormula cData29409 :=
  (.eq cData29745 cData29459)

def cData29747 : TypedFormula cData29408 :=
  (.ex cData16 cData29746)

def cData29748 : TypedFormula cData28795 :=
  (.all cData8 cData29747)

def cData29749 : TypedFormula cData28795 :=
  (.conj cData29748 cData29486)

def cData29750 : List (TypedFormula cData28795) :=
  [cData29350, cData29370, cData29407, cData29448, cData29722, cData29740, cData29749]

def cData29751 : TypedTerm cData28796 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData29752 : TypedTerm cData28796 cData11 :=
  (.snd cData29751)

def cData29753 : TypedTerm cData28796 cData10 :=
  (.snd cData29752)

def cData29754 : TypedTerm cData28796 cData9 :=
  (.snd cData29753)

def cData29755 : TypedTerm cData28796 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData29756 : TypedTerm cData28796 cData6 :=
  (.app cData29754 cData29755)

def cData29757 : List Ty :=
  [cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29758 : TypedTerm cData29757 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData29759 : List Ty :=
  [cData15, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29760 : TypedTerm cData29759 cData15 :=
  (.bound .zero)

def cData29761 : TypedTerm cData29759 cData4 :=
  (.fst cData29760)

def cData29762 : TypedTerm cData29759 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29763 : TypedTerm cData29759 cData4 :=
  .one

def cData29764 : TypedTerm cData29759 cData5 :=
  (.bound (.succ .zero))

def cData29765 : TypedTerm cData29759 cData4 :=
  (.fst cData29764)

def cData29766 : TypedTerm cData29759 cData5 :=
  (.snd cData29760)

def cData29767 : TypedTerm cData29759 cData4 :=
  (.fst cData29766)

def cData29768 : TypedTerm cData29759 cData4 :=
  (.star cData29767)

def cData29769 : TypedTerm cData29759 cData4 :=
  (.mul cData29765 cData29768)

def cData29770 : TypedTerm cData29759 cData4 :=
  (.snd cData29764)

def cData29771 : TypedTerm cData29759 cData4 :=
  (.snd cData29766)

def cData29772 : TypedTerm cData29759 cData4 :=
  (.star cData29771)

def cData29773 : TypedTerm cData29759 cData4 :=
  (.mul cData29770 cData29772)

def cData29774 : TypedTerm cData29759 cData4 :=
  (.add cData29769 cData29773)

def cData29775 : TypedTerm cData29759 cData4 :=
  (.add cData29763 cData29774)

def cData29776 : TypedTerm cData29759 cData4 :=
  (.mul cData29775 cData29775)

def cData29777 : TypedTerm cData29759 cData4 :=
  (.mul cData29776 cData29775)

def cData29778 : TypedTerm cData29759 cData4 :=
  (.neg cData29774)

def cData29779 : TypedTerm cData29759 cData4 :=
  (.add cData29763 cData29778)

def cData29780 : TypedTerm cData29759 cData4 :=
  (.mul cData29779 cData29779)

def cData29781 : TypedTerm cData29759 cData4 :=
  (.mul cData29780 cData29779)

def cData29782 : TypedTerm cData29759 cData4 :=
  (.inv cData29781)

def cData29783 : TypedTerm cData29759 cData4 :=
  (.ite cData29762 cData29777 cData29782)

def cData29784 : TypedTerm cData29759 cData4 :=
  (.mul cData29761 cData29783)

def cData29785 : TypedTerm cData29757 cData4 :=
  (.sum cData29758 cData29784)

def cData29786 : TypedTerm cData28796 cData6 :=
  (.lam cData29785)

def cData29787 : TypedFormula cData28796 :=
  (.eq cData29756 cData29786)

def cData29788 : TypedTerm cData28796 cData5 :=
  (.fst cData29753)

def cData29789 : TypedTerm cData28796 cData4 :=
  (.fst cData29788)

def cData29790 : TypedTerm cData28796 cData4 :=
  (.star cData29789)

def cData29791 : TypedTerm cData28796 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData29792 : TypedTerm cData28796 cData4 :=
  (.fst cData29791)

def cData29793 : TypedTerm cData28796 cData4 :=
  (.mul cData29790 cData29792)

def cData29794 : TypedTerm cData28796 cData4 :=
  (.snd cData29788)

def cData29795 : TypedTerm cData28796 cData4 :=
  (.star cData29794)

def cData29796 : TypedTerm cData28796 cData4 :=
  (.snd cData29791)

def cData29797 : TypedTerm cData28796 cData4 :=
  (.mul cData29795 cData29796)

def cData29798 : TypedTerm cData28796 cData4 :=
  (.add cData29793 cData29797)

def cData29799 : TypedTerm cData28796 cData4 :=
  .zero

def cData29800 : TypedFormula cData28796 :=
  (.eq cData29798 cData29799)

def cData29801 : TypedTerm cData28796 cData4 :=
  (.mul cData29789 cData29796)

def cData29802 : TypedTerm cData28796 cData4 :=
  (.mul cData29794 cData29792)

def cData29803 : TypedTerm cData28796 cData4 :=
  (.neg cData29802)

def cData29804 : TypedTerm cData28796 cData4 :=
  (.add cData29801 cData29803)

def cData29805 : TypedTerm cData28796 cData4 :=
  (.fst cData29752)

def cData29806 : TypedFormula cData28796 :=
  (.eq cData29804 cData29805)

def cData29807 : TypedFormula cData28796 :=
  (.conj cData29800 cData29806)

def cData29808 : TypedTerm cData28796 cData7 :=
  (.fst cData29751)

def cData29809 : List Ty :=
  [cData5, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29810 : TypedTerm cData29809 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29811 : TypedTerm cData29809 cData4 :=
  .one

def cData29812 : TypedTerm cData29809 cData5 :=
  (.bound (.succ .zero))

def cData29813 : TypedTerm cData29809 cData4 :=
  (.fst cData29812)

def cData29814 : TypedTerm cData29809 cData5 :=
  (.bound .zero)

def cData29815 : TypedTerm cData29809 cData4 :=
  (.fst cData29814)

def cData29816 : TypedTerm cData29809 cData4 :=
  (.star cData29815)

def cData29817 : TypedTerm cData29809 cData4 :=
  (.mul cData29813 cData29816)

def cData29818 : TypedTerm cData29809 cData4 :=
  (.snd cData29812)

def cData29819 : TypedTerm cData29809 cData4 :=
  (.snd cData29814)

def cData29820 : TypedTerm cData29809 cData4 :=
  (.star cData29819)

def cData29821 : TypedTerm cData29809 cData4 :=
  (.mul cData29818 cData29820)

def cData29822 : TypedTerm cData29809 cData4 :=
  (.add cData29817 cData29821)

def cData29823 : TypedTerm cData29809 cData4 :=
  (.add cData29811 cData29822)

def cData29824 : TypedTerm cData29809 cData4 :=
  (.mul cData29823 cData29823)

def cData29825 : TypedTerm cData29809 cData4 :=
  (.mul cData29824 cData29823)

def cData29826 : TypedTerm cData29809 cData4 :=
  (.neg cData29822)

def cData29827 : TypedTerm cData29809 cData4 :=
  (.add cData29811 cData29826)

def cData29828 : TypedTerm cData29809 cData4 :=
  (.mul cData29827 cData29827)

def cData29829 : TypedTerm cData29809 cData4 :=
  (.mul cData29828 cData29827)

def cData29830 : TypedTerm cData29809 cData4 :=
  (.inv cData29829)

def cData29831 : TypedTerm cData29809 cData4 :=
  (.ite cData29810 cData29825 cData29830)

def cData29832 : TypedTerm cData29757 cData6 :=
  (.lam cData29831)

def cData29833 : TypedTerm cData28796 cData7 :=
  (.lam cData29832)

def cData29834 : TypedFormula cData28796 :=
  (.eq cData29808 cData29833)

def cData29835 : TypedTerm cData28796 cData4 :=
  (.star cData29805)

def cData29836 : TypedTerm cData28796 cData4 :=
  (.mul cData29835 cData29805)

def cData29837 : TypedTerm cData28796 cData4 :=
  .one

def cData29838 : TypedFormula cData28796 :=
  (.eq cData29836 cData29837)

def cData29839 : TypedTerm cData28796 cData4 :=
  (.mul cData29790 cData29789)

def cData29840 : TypedTerm cData28796 cData4 :=
  (.mul cData29795 cData29794)

def cData29841 : TypedTerm cData28796 cData4 :=
  (.add cData29839 cData29840)

def cData29842 : TypedFormula cData28796 :=
  (.eq cData29841 cData29837)

def cData29843 : TypedFormula cData28796 :=
  (.conj cData29838 cData29842)

def cData29844 : TypedFormula cData28796 :=
  (.conj cData29834 cData29843)

def cData29845 : List Ty :=
  [cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29846 : List Ty :=
  [cData16, cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29847 : TypedTerm cData29846 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData29848 : TypedTerm cData29846 cData11 :=
  (.snd cData29847)

def cData29849 : TypedTerm cData29846 cData10 :=
  (.snd cData29848)

def cData29850 : TypedTerm cData29846 cData9 :=
  (.snd cData29849)

def cData29851 : TypedTerm cData29846 cData8 :=
  (.bound (.succ .zero))

def cData29852 : TypedTerm cData29846 cData6 :=
  (.app cData29850 cData29851)

def cData29853 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29854 : TypedTerm cData29853 cData16 :=
  (.bound (.succ .zero))

def cData29855 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29856 : TypedTerm cData29855 cData15 :=
  (.bound .zero)

def cData29857 : TypedTerm cData29855 cData4 :=
  (.fst cData29856)

def cData29858 : TypedTerm cData29855 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData29859 : TypedTerm cData29855 cData4 :=
  .one

def cData29860 : TypedTerm cData29855 cData5 :=
  (.bound (.succ .zero))

def cData29861 : TypedTerm cData29855 cData4 :=
  (.fst cData29860)

def cData29862 : TypedTerm cData29855 cData5 :=
  (.snd cData29856)

def cData29863 : TypedTerm cData29855 cData4 :=
  (.fst cData29862)

def cData29864 : TypedTerm cData29855 cData4 :=
  (.star cData29863)

def cData29865 : TypedTerm cData29855 cData4 :=
  (.mul cData29861 cData29864)

def cData29866 : TypedTerm cData29855 cData4 :=
  (.snd cData29860)

def cData29867 : TypedTerm cData29855 cData4 :=
  (.snd cData29862)

def cData29868 : TypedTerm cData29855 cData4 :=
  (.star cData29867)

def cData29869 : TypedTerm cData29855 cData4 :=
  (.mul cData29866 cData29868)

def cData29870 : TypedTerm cData29855 cData4 :=
  (.add cData29865 cData29869)

def cData29871 : TypedTerm cData29855 cData4 :=
  (.add cData29859 cData29870)

def cData29872 : TypedTerm cData29855 cData4 :=
  (.mul cData29871 cData29871)

def cData29873 : TypedTerm cData29855 cData4 :=
  (.mul cData29872 cData29871)

def cData29874 : TypedTerm cData29855 cData4 :=
  (.neg cData29870)

def cData29875 : TypedTerm cData29855 cData4 :=
  (.add cData29859 cData29874)

def cData29876 : TypedTerm cData29855 cData4 :=
  (.mul cData29875 cData29875)

def cData29877 : TypedTerm cData29855 cData4 :=
  (.mul cData29876 cData29875)

def cData29878 : TypedTerm cData29855 cData4 :=
  (.inv cData29877)

def cData29879 : TypedTerm cData29855 cData4 :=
  (.ite cData29858 cData29873 cData29878)

def cData29880 : TypedTerm cData29855 cData4 :=
  (.mul cData29857 cData29879)

def cData29881 : TypedTerm cData29853 cData4 :=
  (.sum cData29854 cData29880)

def cData29882 : TypedTerm cData29846 cData6 :=
  (.lam cData29881)

def cData29883 : TypedFormula cData29846 :=
  (.eq cData29852 cData29882)

def cData29884 : TypedFormula cData29845 :=
  (.ex cData16 cData29883)

def cData29885 : TypedFormula cData28796 :=
  (.all cData8 cData29884)

def cData29886 : TypedTerm cData29846 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData29887 : TypedTerm cData29846 cData12 :=
  (.snd cData29886)

def cData29888 : TypedTerm cData29846 cData11 :=
  (.snd cData29887)

def cData29889 : TypedTerm cData29846 cData10 :=
  (.snd cData29888)

def cData29890 : TypedTerm cData29846 cData9 :=
  (.snd cData29889)

def cData29891 : TypedTerm cData29846 cData6 :=
  (.app cData29890 cData29851)

def cData29892 : TypedTerm cData29855 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData29893 : TypedTerm cData29855 cData4 :=
  (.ite cData29892 cData29873 cData29878)

def cData29894 : TypedTerm cData29855 cData4 :=
  (.mul cData29857 cData29893)

def cData29895 : TypedTerm cData29853 cData4 :=
  (.sum cData29854 cData29894)

def cData29896 : TypedTerm cData29846 cData6 :=
  (.lam cData29895)

def cData29897 : TypedFormula cData29846 :=
  (.eq cData29891 cData29896)

def cData29898 : TypedFormula cData29845 :=
  (.ex cData16 cData29897)

def cData29899 : TypedFormula cData28796 :=
  (.all cData8 cData29898)

def cData29900 : TypedTerm cData28796 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData29901 : TypedTerm cData28796 cData7 :=
  (.fst cData29900)

def cData29902 : TypedTerm cData29809 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData29903 : TypedTerm cData29809 cData4 :=
  (.ite cData29902 cData29825 cData29830)

def cData29904 : TypedTerm cData29757 cData6 :=
  (.lam cData29903)

def cData29905 : TypedTerm cData28796 cData7 :=
  (.lam cData29904)

def cData29906 : TypedFormula cData28796 :=
  (.eq cData29901 cData29905)

def cData29907 : TypedTerm cData28796 cData11 :=
  (.snd cData29900)

def cData29908 : TypedTerm cData28796 cData4 :=
  (.fst cData29907)

def cData29909 : TypedTerm cData28796 cData4 :=
  (.star cData29908)

def cData29910 : TypedTerm cData28796 cData4 :=
  (.mul cData29909 cData29908)

def cData29911 : TypedFormula cData28796 :=
  (.eq cData29910 cData29837)

def cData29912 : TypedTerm cData28796 cData10 :=
  (.snd cData29907)

def cData29913 : TypedTerm cData28796 cData5 :=
  (.fst cData29912)

def cData29914 : TypedTerm cData28796 cData4 :=
  (.fst cData29913)

def cData29915 : TypedTerm cData28796 cData4 :=
  (.star cData29914)

def cData29916 : TypedTerm cData28796 cData4 :=
  (.mul cData29915 cData29914)

def cData29917 : TypedTerm cData28796 cData4 :=
  (.snd cData29913)

def cData29918 : TypedTerm cData28796 cData4 :=
  (.star cData29917)

def cData29919 : TypedTerm cData28796 cData4 :=
  (.mul cData29918 cData29917)

def cData29920 : TypedTerm cData28796 cData4 :=
  (.add cData29916 cData29919)

def cData29921 : TypedFormula cData28796 :=
  (.eq cData29920 cData29837)

def cData29922 : TypedFormula cData28796 :=
  (.conj cData29911 cData29921)

def cData29923 : TypedFormula cData28796 :=
  (.conj cData29906 cData29922)

def cData29924 : TypedTerm cData29757 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData29925 : TypedTerm cData29757 cData11 :=
  (.snd cData29924)

def cData29926 : TypedTerm cData29757 cData10 :=
  (.snd cData29925)

def cData29927 : TypedTerm cData29757 cData5 :=
  (.fst cData29926)

def cData29928 : TypedTerm cData29757 cData4 :=
  (.fst cData29927)

def cData29929 : TypedTerm cData29757 cData4 :=
  (.star cData29928)

def cData29930 : TypedTerm cData29757 cData5 :=
  (.bound .zero)

def cData29931 : TypedTerm cData29757 cData4 :=
  (.fst cData29930)

def cData29932 : TypedTerm cData29757 cData4 :=
  (.mul cData29929 cData29931)

def cData29933 : TypedTerm cData29757 cData4 :=
  (.snd cData29927)

def cData29934 : TypedTerm cData29757 cData4 :=
  (.star cData29933)

def cData29935 : TypedTerm cData29757 cData4 :=
  (.snd cData29930)

def cData29936 : TypedTerm cData29757 cData4 :=
  (.mul cData29934 cData29935)

def cData29937 : TypedTerm cData29757 cData4 :=
  (.add cData29932 cData29936)

def cData29938 : TypedTerm cData29757 cData4 :=
  .zero

def cData29939 : TypedFormula cData29757 :=
  (.eq cData29937 cData29938)

def cData29940 : TypedTerm cData29757 cData4 :=
  (.mul cData29928 cData29935)

def cData29941 : TypedTerm cData29757 cData4 :=
  (.mul cData29933 cData29931)

def cData29942 : TypedTerm cData29757 cData4 :=
  (.neg cData29941)

def cData29943 : TypedTerm cData29757 cData4 :=
  (.add cData29940 cData29942)

def cData29944 : TypedTerm cData29757 cData4 :=
  (.fst cData29925)

def cData29945 : TypedFormula cData29757 :=
  (.eq cData29943 cData29944)

def cData29946 : TypedFormula cData29757 :=
  (.conj cData29939 cData29945)

def cData29947 : TypedTerm cData29757 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData29948 : TypedTerm cData29757 cData7 :=
  (.fst cData29947)

def cData29949 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData29950 : TypedTerm cData29949 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData29951 : TypedTerm cData29949 cData7 :=
  (.fst cData29950)

def cData29952 : TypedTerm cData29949 cData11 :=
  (.snd cData29950)

def cData29953 : TypedTerm cData29949 cData10 :=
  (.snd cData29952)

def cData29954 : TypedTerm cData29949 cData5 :=
  (.fst cData29953)

def cData29955 : TypedTerm cData29949 cData4 :=
  (.fst cData29954)

def cData29956 : TypedTerm cData29949 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData29957 : TypedTerm cData29949 cData4 :=
  (.fst cData29956)

def cData29958 : TypedTerm cData29949 cData4 :=
  (.star cData29957)

def cData29959 : TypedTerm cData29949 cData4 :=
  (.mul cData29955 cData29958)

def cData29960 : TypedTerm cData29949 cData4 :=
  (.star cData29955)

def cData29961 : TypedTerm cData29949 cData4 :=
  (.mul cData29957 cData29960)

def cData29962 : TypedTerm cData29949 cData4 :=
  (.neg cData29961)

def cData29963 : TypedTerm cData29949 cData4 :=
  (.add cData29959 cData29962)

def cData29964 : TypedTerm cData29949 cData4 :=
  (.snd cData29954)

def cData29965 : TypedTerm cData29949 cData4 :=
  (.snd cData29956)

def cData29966 : TypedTerm cData29949 cData4 :=
  (.star cData29965)

def cData29967 : TypedTerm cData29949 cData4 :=
  (.mul cData29964 cData29966)

def cData29968 : TypedTerm cData29949 cData4 :=
  (.star cData29964)

def cData29969 : TypedTerm cData29949 cData4 :=
  (.mul cData29965 cData29968)

def cData29970 : TypedTerm cData29949 cData4 :=
  (.neg cData29969)

def cData29971 : TypedTerm cData29949 cData4 :=
  (.add cData29967 cData29970)

def cData29972 : TypedTerm cData29949 cData4 :=
  (.add cData29963 cData29971)

def cData29973 : TypedTerm cData29949 cData4 :=
  (.add cData29963 cData29972)

def cData29974 : TypedTerm cData29949 cData5 :=
  (.bound (.succ .zero))

def cData29975 : TypedTerm cData29949 cData4 :=
  (.fst cData29974)

def cData29976 : TypedTerm cData29949 cData4 :=
  (.mul cData29973 cData29975)

def cData29977 : TypedTerm cData29949 cData4 :=
  (.mul cData29955 cData29966)

def cData29978 : TypedTerm cData29949 cData4 :=
  (.mul cData29957 cData29968)

def cData29979 : TypedTerm cData29949 cData4 :=
  (.neg cData29978)

def cData29980 : TypedTerm cData29949 cData4 :=
  (.add cData29977 cData29979)

def cData29981 : TypedTerm cData29949 cData4 :=
  (.snd cData29974)

def cData29982 : TypedTerm cData29949 cData4 :=
  (.mul cData29980 cData29981)

def cData29983 : TypedTerm cData29949 cData4 :=
  (.add cData29976 cData29982)

def cData29984 : TypedTerm cData29949 cData4 :=
  (.mul cData29964 cData29958)

def cData29985 : TypedTerm cData29949 cData4 :=
  (.mul cData29965 cData29960)

def cData29986 : TypedTerm cData29949 cData4 :=
  (.neg cData29985)

def cData29987 : TypedTerm cData29949 cData4 :=
  (.add cData29984 cData29986)

def cData29988 : TypedTerm cData29949 cData4 :=
  (.mul cData29987 cData29975)

def cData29989 : TypedTerm cData29949 cData4 :=
  (.add cData29971 cData29972)

def cData29990 : TypedTerm cData29949 cData4 :=
  (.mul cData29989 cData29981)

def cData29991 : TypedTerm cData29949 cData4 :=
  (.add cData29988 cData29990)

def cData29992 : TypedTerm cData29949 cData5 :=
  (.pair cData29983 cData29991)

def cData29993 : TypedTerm cData29949 cData6 :=
  (.app cData29951 cData29992)

def cData29994 : TypedTerm cData29949 cData5 :=
  (.bound .zero)

def cData29995 : TypedTerm cData29949 cData4 :=
  (.fst cData29994)

def cData29996 : TypedTerm cData29949 cData4 :=
  (.mul cData29973 cData29995)

def cData29997 : TypedTerm cData29949 cData4 :=
  (.snd cData29994)

def cData29998 : TypedTerm cData29949 cData4 :=
  (.mul cData29980 cData29997)

def cData29999 : TypedTerm cData29949 cData4 :=
  (.add cData29996 cData29998)

def cData30000 : TypedTerm cData29949 cData4 :=
  (.mul cData29987 cData29995)

def cData30001 : TypedTerm cData29949 cData4 :=
  (.mul cData29989 cData29997)

def cData30002 : TypedTerm cData29949 cData4 :=
  (.add cData30000 cData30001)

def cData30003 : TypedTerm cData29949 cData5 :=
  (.pair cData29999 cData30002)

def cData30004 : TypedTerm cData29949 cData4 :=
  (.app cData29993 cData30003)

def cData30005 : TypedTerm cData29809 cData6 :=
  (.lam cData30004)

def cData30006 : TypedTerm cData29757 cData7 :=
  (.lam cData30005)

def cData30007 : TypedFormula cData29757 :=
  (.eq cData29948 cData30006)

def cData30008 : TypedTerm cData29757 cData12 :=
  (.snd cData29947)

def cData30009 : TypedTerm cData29757 cData7 :=
  (.fst cData30008)

def cData30010 : TypedFormula cData29757 :=
  (.eq cData30009 cData29948)

def cData30011 : TypedTerm cData29757 cData11 :=
  (.snd cData30008)

def cData30012 : TypedTerm cData29757 cData4 :=
  (.fst cData30011)

def cData30013 : TypedFormula cData29757 :=
  (.eq cData30012 cData29944)

def cData30014 : TypedTerm cData29757 cData10 :=
  (.snd cData30011)

def cData30015 : TypedTerm cData29757 cData5 :=
  (.fst cData30014)

def cData30016 : TypedTerm cData29757 cData4 :=
  (.star cData29931)

def cData30017 : TypedTerm cData29757 cData4 :=
  (.mul cData29928 cData30016)

def cData30018 : TypedTerm cData29757 cData4 :=
  (.mul cData29931 cData29929)

def cData30019 : TypedTerm cData29757 cData4 :=
  (.neg cData30018)

def cData30020 : TypedTerm cData29757 cData4 :=
  (.add cData30017 cData30019)

def cData30021 : TypedTerm cData29757 cData4 :=
  (.star cData29935)

def cData30022 : TypedTerm cData29757 cData4 :=
  (.mul cData29933 cData30021)

def cData30023 : TypedTerm cData29757 cData4 :=
  (.mul cData29935 cData29934)

def cData30024 : TypedTerm cData29757 cData4 :=
  (.neg cData30023)

def cData30025 : TypedTerm cData29757 cData4 :=
  (.add cData30022 cData30024)

def cData30026 : TypedTerm cData29757 cData4 :=
  (.add cData30020 cData30025)

def cData30027 : TypedTerm cData29757 cData4 :=
  (.add cData30020 cData30026)

def cData30028 : TypedTerm cData29757 cData4 :=
  (.mul cData30027 cData29928)

def cData30029 : TypedTerm cData29757 cData4 :=
  (.mul cData29928 cData30021)

def cData30030 : TypedTerm cData29757 cData4 :=
  (.mul cData29931 cData29934)

def cData30031 : TypedTerm cData29757 cData4 :=
  (.neg cData30030)

def cData30032 : TypedTerm cData29757 cData4 :=
  (.add cData30029 cData30031)

def cData30033 : TypedTerm cData29757 cData4 :=
  (.mul cData30032 cData29933)

def cData30034 : TypedTerm cData29757 cData4 :=
  (.add cData30028 cData30033)

def cData30035 : TypedTerm cData29757 cData4 :=
  (.mul cData29933 cData30016)

def cData30036 : TypedTerm cData29757 cData4 :=
  (.mul cData29935 cData29929)

def cData30037 : TypedTerm cData29757 cData4 :=
  (.neg cData30036)

def cData30038 : TypedTerm cData29757 cData4 :=
  (.add cData30035 cData30037)

def cData30039 : TypedTerm cData29757 cData4 :=
  (.mul cData30038 cData29928)

def cData30040 : TypedTerm cData29757 cData4 :=
  (.add cData30025 cData30026)

def cData30041 : TypedTerm cData29757 cData4 :=
  (.mul cData30040 cData29933)

def cData30042 : TypedTerm cData29757 cData4 :=
  (.add cData30039 cData30041)

def cData30043 : TypedTerm cData29757 cData5 :=
  (.pair cData30034 cData30042)

def cData30044 : TypedFormula cData29757 :=
  (.eq cData30015 cData30043)

def cData30045 : List Ty :=
  [cData8, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30046 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30047 : TypedTerm cData30046 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData30048 : TypedTerm cData30046 cData11 :=
  (.snd cData30047)

def cData30049 : TypedTerm cData30046 cData10 :=
  (.snd cData30048)

def cData30050 : TypedTerm cData30046 cData9 :=
  (.snd cData30049)

def cData30051 : TypedTerm cData30046 cData8 :=
  (.bound (.succ .zero))

def cData30052 : TypedTerm cData30046 cData6 :=
  (.app cData30050 cData30051)

def cData30053 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30054 : TypedTerm cData30053 cData16 :=
  (.bound (.succ .zero))

def cData30055 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30056 : TypedTerm cData30055 cData15 :=
  (.bound .zero)

def cData30057 : TypedTerm cData30055 cData4 :=
  (.fst cData30056)

def cData30058 : TypedTerm cData30055 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData30059 : TypedTerm cData30055 cData4 :=
  .one

def cData30060 : TypedTerm cData30055 cData5 :=
  (.bound (.succ .zero))

def cData30061 : TypedTerm cData30055 cData4 :=
  (.fst cData30060)

def cData30062 : TypedTerm cData30055 cData5 :=
  (.snd cData30056)

def cData30063 : TypedTerm cData30055 cData4 :=
  (.fst cData30062)

def cData30064 : TypedTerm cData30055 cData4 :=
  (.star cData30063)

def cData30065 : TypedTerm cData30055 cData4 :=
  (.mul cData30061 cData30064)

def cData30066 : TypedTerm cData30055 cData4 :=
  (.snd cData30060)

def cData30067 : TypedTerm cData30055 cData4 :=
  (.snd cData30062)

def cData30068 : TypedTerm cData30055 cData4 :=
  (.star cData30067)

def cData30069 : TypedTerm cData30055 cData4 :=
  (.mul cData30066 cData30068)

def cData30070 : TypedTerm cData30055 cData4 :=
  (.add cData30065 cData30069)

def cData30071 : TypedTerm cData30055 cData4 :=
  (.add cData30059 cData30070)

def cData30072 : TypedTerm cData30055 cData4 :=
  (.mul cData30071 cData30071)

def cData30073 : TypedTerm cData30055 cData4 :=
  (.mul cData30072 cData30071)

def cData30074 : TypedTerm cData30055 cData4 :=
  (.neg cData30070)

def cData30075 : TypedTerm cData30055 cData4 :=
  (.add cData30059 cData30074)

def cData30076 : TypedTerm cData30055 cData4 :=
  (.mul cData30075 cData30075)

def cData30077 : TypedTerm cData30055 cData4 :=
  (.mul cData30076 cData30075)

def cData30078 : TypedTerm cData30055 cData4 :=
  (.inv cData30077)

def cData30079 : TypedTerm cData30055 cData4 :=
  (.ite cData30058 cData30073 cData30078)

def cData30080 : TypedTerm cData30055 cData4 :=
  (.mul cData30057 cData30079)

def cData30081 : TypedTerm cData30053 cData4 :=
  (.sum cData30054 cData30080)

def cData30082 : TypedTerm cData30046 cData6 :=
  (.lam cData30081)

def cData30083 : TypedFormula cData30046 :=
  (.eq cData30052 cData30082)

def cData30084 : TypedTerm cData30046 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30085 : TypedTerm cData30046 cData12 :=
  (.snd cData30084)

def cData30086 : TypedTerm cData30046 cData11 :=
  (.snd cData30085)

def cData30087 : TypedTerm cData30046 cData10 :=
  (.snd cData30086)

def cData30088 : TypedTerm cData30046 cData9 :=
  (.snd cData30087)

def cData30089 : TypedTerm cData30046 cData6 :=
  (.app cData30088 cData30051)

def cData30090 : TypedTerm cData30055 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData30091 : TypedTerm cData30055 cData11 :=
  (.snd cData30090)

def cData30092 : TypedTerm cData30055 cData10 :=
  (.snd cData30091)

def cData30093 : TypedTerm cData30055 cData5 :=
  (.fst cData30092)

def cData30094 : TypedTerm cData30055 cData4 :=
  (.fst cData30093)

def cData30095 : TypedTerm cData30055 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData30096 : TypedTerm cData30055 cData4 :=
  (.fst cData30095)

def cData30097 : TypedTerm cData30055 cData4 :=
  (.star cData30096)

def cData30098 : TypedTerm cData30055 cData4 :=
  (.mul cData30094 cData30097)

def cData30099 : TypedTerm cData30055 cData4 :=
  (.star cData30094)

def cData30100 : TypedTerm cData30055 cData4 :=
  (.mul cData30096 cData30099)

def cData30101 : TypedTerm cData30055 cData4 :=
  (.neg cData30100)

def cData30102 : TypedTerm cData30055 cData4 :=
  (.add cData30098 cData30101)

def cData30103 : TypedTerm cData30055 cData4 :=
  (.snd cData30093)

def cData30104 : TypedTerm cData30055 cData4 :=
  (.snd cData30095)

def cData30105 : TypedTerm cData30055 cData4 :=
  (.star cData30104)

def cData30106 : TypedTerm cData30055 cData4 :=
  (.mul cData30103 cData30105)

def cData30107 : TypedTerm cData30055 cData4 :=
  (.star cData30103)

def cData30108 : TypedTerm cData30055 cData4 :=
  (.mul cData30104 cData30107)

def cData30109 : TypedTerm cData30055 cData4 :=
  (.neg cData30108)

def cData30110 : TypedTerm cData30055 cData4 :=
  (.add cData30106 cData30109)

def cData30111 : TypedTerm cData30055 cData4 :=
  (.add cData30102 cData30110)

def cData30112 : TypedTerm cData30055 cData4 :=
  (.add cData30102 cData30111)

def cData30113 : TypedTerm cData30055 cData4 :=
  (.mul cData30112 cData30063)

def cData30114 : TypedTerm cData30055 cData4 :=
  (.mul cData30094 cData30105)

def cData30115 : TypedTerm cData30055 cData4 :=
  (.mul cData30096 cData30107)

def cData30116 : TypedTerm cData30055 cData4 :=
  (.neg cData30115)

def cData30117 : TypedTerm cData30055 cData4 :=
  (.add cData30114 cData30116)

def cData30118 : TypedTerm cData30055 cData4 :=
  (.mul cData30117 cData30067)

def cData30119 : TypedTerm cData30055 cData4 :=
  (.add cData30113 cData30118)

def cData30120 : TypedTerm cData30055 cData4 :=
  (.mul cData30103 cData30097)

def cData30121 : TypedTerm cData30055 cData4 :=
  (.mul cData30104 cData30099)

def cData30122 : TypedTerm cData30055 cData4 :=
  (.neg cData30121)

def cData30123 : TypedTerm cData30055 cData4 :=
  (.add cData30120 cData30122)

def cData30124 : TypedTerm cData30055 cData4 :=
  (.mul cData30123 cData30063)

def cData30125 : TypedTerm cData30055 cData4 :=
  (.add cData30110 cData30111)

def cData30126 : TypedTerm cData30055 cData4 :=
  (.mul cData30125 cData30067)

def cData30127 : TypedTerm cData30055 cData4 :=
  (.add cData30124 cData30126)

def cData30128 : TypedTerm cData30055 cData5 :=
  (.pair cData30119 cData30127)

def cData30129 : TypedTerm cData30055 cData4 :=
  (.fst cData30128)

def cData30130 : TypedTerm cData30055 cData4 :=
  (.star cData30129)

def cData30131 : TypedTerm cData30055 cData4 :=
  (.mul cData30061 cData30130)

def cData30132 : TypedTerm cData30055 cData4 :=
  (.snd cData30128)

def cData30133 : TypedTerm cData30055 cData4 :=
  (.star cData30132)

def cData30134 : TypedTerm cData30055 cData4 :=
  (.mul cData30066 cData30133)

def cData30135 : TypedTerm cData30055 cData4 :=
  (.add cData30131 cData30134)

def cData30136 : TypedTerm cData30055 cData4 :=
  (.add cData30059 cData30135)

def cData30137 : TypedTerm cData30055 cData4 :=
  (.mul cData30136 cData30136)

def cData30138 : TypedTerm cData30055 cData4 :=
  (.mul cData30137 cData30136)

def cData30139 : TypedTerm cData30055 cData4 :=
  (.neg cData30135)

def cData30140 : TypedTerm cData30055 cData4 :=
  (.add cData30059 cData30139)

def cData30141 : TypedTerm cData30055 cData4 :=
  (.mul cData30140 cData30140)

def cData30142 : TypedTerm cData30055 cData4 :=
  (.mul cData30141 cData30140)

def cData30143 : TypedTerm cData30055 cData4 :=
  (.inv cData30142)

def cData30144 : TypedTerm cData30055 cData4 :=
  (.ite cData30058 cData30138 cData30143)

def cData30145 : TypedTerm cData30055 cData4 :=
  (.mul cData30057 cData30144)

def cData30146 : TypedTerm cData30053 cData4 :=
  (.sum cData30054 cData30145)

def cData30147 : TypedTerm cData30046 cData6 :=
  (.lam cData30146)

def cData30148 : TypedFormula cData30046 :=
  (.eq cData30089 cData30147)

def cData30149 : TypedFormula cData30046 :=
  (.imp cData30083 cData30148)

def cData30150 : TypedFormula cData30045 :=
  (.all cData16 cData30149)

def cData30151 : TypedFormula cData29757 :=
  (.all cData8 cData30150)

def cData30152 : TypedFormula cData29757 :=
  (.conj cData30044 cData30151)

def cData30153 : TypedFormula cData29757 :=
  (.conj cData30013 cData30152)

def cData30154 : TypedFormula cData29757 :=
  (.conj cData30010 cData30153)

def cData30155 : TypedFormula cData29757 :=
  (.conj cData30007 cData30154)

def cData30156 : TypedFormula cData29757 :=
  (.conj cData29946 cData30155)

def cData30157 : TypedFormula cData28796 :=
  (.ex cData5 cData30156)

def cData30158 : TypedFormula cData28796 :=
  (.conj cData29923 cData30157)

def cData30159 : TypedFormula cData28796 :=
  (.conj cData29899 cData30158)

def cData30160 : TypedTerm cData28796 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData30161 : TypedTerm cData28796 cData4 :=
  (.fst cData30160)

def cData30162 : TypedTerm cData28796 cData4 :=
  (.mul cData29915 cData30161)

def cData30163 : TypedTerm cData28796 cData4 :=
  (.snd cData30160)

def cData30164 : TypedTerm cData28796 cData4 :=
  (.mul cData29918 cData30163)

def cData30165 : TypedTerm cData28796 cData4 :=
  (.add cData30162 cData30164)

def cData30166 : TypedFormula cData28796 :=
  (.eq cData30165 cData29799)

def cData30167 : TypedTerm cData28796 cData4 :=
  (.mul cData29914 cData30163)

def cData30168 : TypedTerm cData28796 cData4 :=
  (.mul cData29917 cData30161)

def cData30169 : TypedTerm cData28796 cData4 :=
  (.neg cData30168)

def cData30170 : TypedTerm cData28796 cData4 :=
  (.add cData30167 cData30169)

def cData30171 : TypedFormula cData28796 :=
  (.eq cData30170 cData29908)

def cData30172 : TypedFormula cData28796 :=
  (.conj cData30166 cData30171)

def cData30173 : TypedTerm cData29757 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData30174 : TypedFormula cData29757 :=
  (.eq cData29930 cData30173)

def cData30175 : TypedFormula cData29757 :=
  (.imp cData29946 cData30174)

def cData30176 : TypedFormula cData28796 :=
  (.all cData5 cData30175)

def cData30177 : TypedFormula cData28796 :=
  (.conj cData30172 cData30176)

def cData30178 : TypedTerm cData29846 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData30179 : TypedTerm cData29846 cData11 :=
  (.snd cData30178)

def cData30180 : TypedTerm cData29846 cData10 :=
  (.snd cData30179)

def cData30181 : TypedTerm cData29846 cData9 :=
  (.snd cData30180)

def cData30182 : TypedTerm cData29846 cData6 :=
  (.app cData30181 cData29851)

def cData30183 : TypedFormula cData29846 :=
  (.eq cData30182 cData29896)

def cData30184 : TypedFormula cData29845 :=
  (.ex cData16 cData30183)

def cData30185 : TypedFormula cData28796 :=
  (.all cData8 cData30184)

def cData30186 : TypedFormula cData28796 :=
  (.conj cData30185 cData29923)

def cData30187 : List (TypedFormula cData28796) :=
  [cData29787, cData29807, cData29844, cData29885, cData30159, cData30177, cData30186]

def cData30188 : TypedTerm cData28797 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData30189 : TypedTerm cData28797 cData11 :=
  (.snd cData30188)

def cData30190 : TypedTerm cData28797 cData10 :=
  (.snd cData30189)

def cData30191 : TypedTerm cData28797 cData9 :=
  (.snd cData30190)

def cData30192 : TypedTerm cData28797 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData30193 : TypedTerm cData28797 cData6 :=
  (.app cData30191 cData30192)

def cData30194 : List Ty :=
  [cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30195 : TypedTerm cData30194 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData30196 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30197 : TypedTerm cData30196 cData15 :=
  (.bound .zero)

def cData30198 : TypedTerm cData30196 cData4 :=
  (.fst cData30197)

def cData30199 : TypedTerm cData30196 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData30200 : TypedTerm cData30196 cData4 :=
  .one

def cData30201 : TypedTerm cData30196 cData5 :=
  (.bound (.succ .zero))

def cData30202 : TypedTerm cData30196 cData4 :=
  (.fst cData30201)

def cData30203 : TypedTerm cData30196 cData5 :=
  (.snd cData30197)

def cData30204 : TypedTerm cData30196 cData4 :=
  (.fst cData30203)

def cData30205 : TypedTerm cData30196 cData4 :=
  (.star cData30204)

def cData30206 : TypedTerm cData30196 cData4 :=
  (.mul cData30202 cData30205)

def cData30207 : TypedTerm cData30196 cData4 :=
  (.snd cData30201)

def cData30208 : TypedTerm cData30196 cData4 :=
  (.snd cData30203)

def cData30209 : TypedTerm cData30196 cData4 :=
  (.star cData30208)

def cData30210 : TypedTerm cData30196 cData4 :=
  (.mul cData30207 cData30209)

def cData30211 : TypedTerm cData30196 cData4 :=
  (.add cData30206 cData30210)

def cData30212 : TypedTerm cData30196 cData4 :=
  (.add cData30200 cData30211)

def cData30213 : TypedTerm cData30196 cData4 :=
  (.mul cData30212 cData30212)

def cData30214 : TypedTerm cData30196 cData4 :=
  (.mul cData30213 cData30212)

def cData30215 : TypedTerm cData30196 cData4 :=
  (.neg cData30211)

def cData30216 : TypedTerm cData30196 cData4 :=
  (.add cData30200 cData30215)

def cData30217 : TypedTerm cData30196 cData4 :=
  (.mul cData30216 cData30216)

def cData30218 : TypedTerm cData30196 cData4 :=
  (.mul cData30217 cData30216)

def cData30219 : TypedTerm cData30196 cData4 :=
  (.inv cData30218)

def cData30220 : TypedTerm cData30196 cData4 :=
  (.ite cData30199 cData30214 cData30219)

def cData30221 : TypedTerm cData30196 cData4 :=
  (.mul cData30198 cData30220)

def cData30222 : TypedTerm cData30194 cData4 :=
  (.sum cData30195 cData30221)

def cData30223 : TypedTerm cData28797 cData6 :=
  (.lam cData30222)

def cData30224 : TypedFormula cData28797 :=
  (.eq cData30193 cData30223)

def cData30225 : TypedTerm cData28797 cData5 :=
  (.fst cData30190)

def cData30226 : TypedTerm cData28797 cData4 :=
  (.fst cData30225)

def cData30227 : TypedTerm cData28797 cData4 :=
  (.star cData30226)

def cData30228 : TypedTerm cData28797 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData30229 : TypedTerm cData28797 cData4 :=
  (.fst cData30228)

def cData30230 : TypedTerm cData28797 cData4 :=
  (.mul cData30227 cData30229)

def cData30231 : TypedTerm cData28797 cData4 :=
  (.snd cData30225)

def cData30232 : TypedTerm cData28797 cData4 :=
  (.star cData30231)

def cData30233 : TypedTerm cData28797 cData4 :=
  (.snd cData30228)

def cData30234 : TypedTerm cData28797 cData4 :=
  (.mul cData30232 cData30233)

def cData30235 : TypedTerm cData28797 cData4 :=
  (.add cData30230 cData30234)

def cData30236 : TypedTerm cData28797 cData4 :=
  .zero

def cData30237 : TypedFormula cData28797 :=
  (.eq cData30235 cData30236)

def cData30238 : TypedTerm cData28797 cData4 :=
  (.mul cData30226 cData30233)

def cData30239 : TypedTerm cData28797 cData4 :=
  (.mul cData30231 cData30229)

def cData30240 : TypedTerm cData28797 cData4 :=
  (.neg cData30239)

def cData30241 : TypedTerm cData28797 cData4 :=
  (.add cData30238 cData30240)

def cData30242 : TypedTerm cData28797 cData4 :=
  (.fst cData30189)

def cData30243 : TypedFormula cData28797 :=
  (.eq cData30241 cData30242)

def cData30244 : TypedFormula cData28797 :=
  (.conj cData30237 cData30243)

def cData30245 : TypedTerm cData28797 cData7 :=
  (.fst cData30188)

def cData30246 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30247 : TypedTerm cData30246 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData30248 : TypedTerm cData30246 cData4 :=
  .one

def cData30249 : TypedTerm cData30246 cData5 :=
  (.bound (.succ .zero))

def cData30250 : TypedTerm cData30246 cData4 :=
  (.fst cData30249)

def cData30251 : TypedTerm cData30246 cData5 :=
  (.bound .zero)

def cData30252 : TypedTerm cData30246 cData4 :=
  (.fst cData30251)

def cData30253 : TypedTerm cData30246 cData4 :=
  (.star cData30252)

def cData30254 : TypedTerm cData30246 cData4 :=
  (.mul cData30250 cData30253)

def cData30255 : TypedTerm cData30246 cData4 :=
  (.snd cData30249)

def cData30256 : TypedTerm cData30246 cData4 :=
  (.snd cData30251)

def cData30257 : TypedTerm cData30246 cData4 :=
  (.star cData30256)

def cData30258 : TypedTerm cData30246 cData4 :=
  (.mul cData30255 cData30257)

def cData30259 : TypedTerm cData30246 cData4 :=
  (.add cData30254 cData30258)

def cData30260 : TypedTerm cData30246 cData4 :=
  (.add cData30248 cData30259)

def cData30261 : TypedTerm cData30246 cData4 :=
  (.mul cData30260 cData30260)

def cData30262 : TypedTerm cData30246 cData4 :=
  (.mul cData30261 cData30260)

def cData30263 : TypedTerm cData30246 cData4 :=
  (.neg cData30259)

def cData30264 : TypedTerm cData30246 cData4 :=
  (.add cData30248 cData30263)

def cData30265 : TypedTerm cData30246 cData4 :=
  (.mul cData30264 cData30264)

def cData30266 : TypedTerm cData30246 cData4 :=
  (.mul cData30265 cData30264)

def cData30267 : TypedTerm cData30246 cData4 :=
  (.inv cData30266)

def cData30268 : TypedTerm cData30246 cData4 :=
  (.ite cData30247 cData30262 cData30267)

def cData30269 : TypedTerm cData30194 cData6 :=
  (.lam cData30268)

def cData30270 : TypedTerm cData28797 cData7 :=
  (.lam cData30269)

def cData30271 : TypedFormula cData28797 :=
  (.eq cData30245 cData30270)

def cData30272 : TypedTerm cData28797 cData4 :=
  (.star cData30242)

def cData30273 : TypedTerm cData28797 cData4 :=
  (.mul cData30272 cData30242)

def cData30274 : TypedTerm cData28797 cData4 :=
  .one

def cData30275 : TypedFormula cData28797 :=
  (.eq cData30273 cData30274)

def cData30276 : TypedTerm cData28797 cData4 :=
  (.mul cData30227 cData30226)

def cData30277 : TypedTerm cData28797 cData4 :=
  (.mul cData30232 cData30231)

def cData30278 : TypedTerm cData28797 cData4 :=
  (.add cData30276 cData30277)

def cData30279 : TypedFormula cData28797 :=
  (.eq cData30278 cData30274)

def cData30280 : TypedFormula cData28797 :=
  (.conj cData30275 cData30279)

def cData30281 : TypedFormula cData28797 :=
  (.conj cData30271 cData30280)

def cData30282 : List Ty :=
  [cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30283 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30284 : TypedTerm cData30283 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData30285 : TypedTerm cData30283 cData11 :=
  (.snd cData30284)

def cData30286 : TypedTerm cData30283 cData10 :=
  (.snd cData30285)

def cData30287 : TypedTerm cData30283 cData9 :=
  (.snd cData30286)

def cData30288 : TypedTerm cData30283 cData8 :=
  (.bound (.succ .zero))

def cData30289 : TypedTerm cData30283 cData6 :=
  (.app cData30287 cData30288)

def cData30290 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30291 : TypedTerm cData30290 cData16 :=
  (.bound (.succ .zero))

def cData30292 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30293 : TypedTerm cData30292 cData15 :=
  (.bound .zero)

def cData30294 : TypedTerm cData30292 cData4 :=
  (.fst cData30293)

def cData30295 : TypedTerm cData30292 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData30296 : TypedTerm cData30292 cData4 :=
  .one

def cData30297 : TypedTerm cData30292 cData5 :=
  (.bound (.succ .zero))

def cData30298 : TypedTerm cData30292 cData4 :=
  (.fst cData30297)

def cData30299 : TypedTerm cData30292 cData5 :=
  (.snd cData30293)

def cData30300 : TypedTerm cData30292 cData4 :=
  (.fst cData30299)

def cData30301 : TypedTerm cData30292 cData4 :=
  (.star cData30300)

def cData30302 : TypedTerm cData30292 cData4 :=
  (.mul cData30298 cData30301)

def cData30303 : TypedTerm cData30292 cData4 :=
  (.snd cData30297)

def cData30304 : TypedTerm cData30292 cData4 :=
  (.snd cData30299)

def cData30305 : TypedTerm cData30292 cData4 :=
  (.star cData30304)

def cData30306 : TypedTerm cData30292 cData4 :=
  (.mul cData30303 cData30305)

def cData30307 : TypedTerm cData30292 cData4 :=
  (.add cData30302 cData30306)

def cData30308 : TypedTerm cData30292 cData4 :=
  (.add cData30296 cData30307)

def cData30309 : TypedTerm cData30292 cData4 :=
  (.mul cData30308 cData30308)

def cData30310 : TypedTerm cData30292 cData4 :=
  (.mul cData30309 cData30308)

def cData30311 : TypedTerm cData30292 cData4 :=
  (.neg cData30307)

def cData30312 : TypedTerm cData30292 cData4 :=
  (.add cData30296 cData30311)

def cData30313 : TypedTerm cData30292 cData4 :=
  (.mul cData30312 cData30312)

def cData30314 : TypedTerm cData30292 cData4 :=
  (.mul cData30313 cData30312)

def cData30315 : TypedTerm cData30292 cData4 :=
  (.inv cData30314)

def cData30316 : TypedTerm cData30292 cData4 :=
  (.ite cData30295 cData30310 cData30315)

def cData30317 : TypedTerm cData30292 cData4 :=
  (.mul cData30294 cData30316)

def cData30318 : TypedTerm cData30290 cData4 :=
  (.sum cData30291 cData30317)

def cData30319 : TypedTerm cData30283 cData6 :=
  (.lam cData30318)

def cData30320 : TypedFormula cData30283 :=
  (.eq cData30289 cData30319)

def cData30321 : TypedFormula cData30282 :=
  (.ex cData16 cData30320)

def cData30322 : TypedFormula cData28797 :=
  (.all cData8 cData30321)

def cData30323 : TypedTerm cData30283 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30324 : TypedTerm cData30283 cData12 :=
  (.snd cData30323)

def cData30325 : TypedTerm cData30283 cData11 :=
  (.snd cData30324)

def cData30326 : TypedTerm cData30283 cData10 :=
  (.snd cData30325)

def cData30327 : TypedTerm cData30283 cData9 :=
  (.snd cData30326)

def cData30328 : TypedTerm cData30283 cData6 :=
  (.app cData30327 cData30288)

def cData30329 : TypedTerm cData30292 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData30330 : TypedTerm cData30292 cData4 :=
  (.ite cData30329 cData30310 cData30315)

def cData30331 : TypedTerm cData30292 cData4 :=
  (.mul cData30294 cData30330)

def cData30332 : TypedTerm cData30290 cData4 :=
  (.sum cData30291 cData30331)

def cData30333 : TypedTerm cData30283 cData6 :=
  (.lam cData30332)

def cData30334 : TypedFormula cData30283 :=
  (.eq cData30328 cData30333)

def cData30335 : TypedFormula cData30282 :=
  (.ex cData16 cData30334)

def cData30336 : TypedFormula cData28797 :=
  (.all cData8 cData30335)

def cData30337 : TypedTerm cData28797 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30338 : TypedTerm cData28797 cData7 :=
  (.fst cData30337)

def cData30339 : TypedTerm cData30246 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData30340 : TypedTerm cData30246 cData4 :=
  (.ite cData30339 cData30262 cData30267)

def cData30341 : TypedTerm cData30194 cData6 :=
  (.lam cData30340)

def cData30342 : TypedTerm cData28797 cData7 :=
  (.lam cData30341)

def cData30343 : TypedFormula cData28797 :=
  (.eq cData30338 cData30342)

def cData30344 : TypedTerm cData28797 cData11 :=
  (.snd cData30337)

def cData30345 : TypedTerm cData28797 cData4 :=
  (.fst cData30344)

def cData30346 : TypedTerm cData28797 cData4 :=
  (.star cData30345)

def cData30347 : TypedTerm cData28797 cData4 :=
  (.mul cData30346 cData30345)

def cData30348 : TypedFormula cData28797 :=
  (.eq cData30347 cData30274)

def cData30349 : TypedTerm cData28797 cData10 :=
  (.snd cData30344)

def cData30350 : TypedTerm cData28797 cData5 :=
  (.fst cData30349)

def cData30351 : TypedTerm cData28797 cData4 :=
  (.fst cData30350)

def cData30352 : TypedTerm cData28797 cData4 :=
  (.star cData30351)

def cData30353 : TypedTerm cData28797 cData4 :=
  (.mul cData30352 cData30351)

def cData30354 : TypedTerm cData28797 cData4 :=
  (.snd cData30350)

def cData30355 : TypedTerm cData28797 cData4 :=
  (.star cData30354)

def cData30356 : TypedTerm cData28797 cData4 :=
  (.mul cData30355 cData30354)

def cData30357 : TypedTerm cData28797 cData4 :=
  (.add cData30353 cData30356)

def cData30358 : TypedFormula cData28797 :=
  (.eq cData30357 cData30274)

def cData30359 : TypedFormula cData28797 :=
  (.conj cData30348 cData30358)

def cData30360 : TypedFormula cData28797 :=
  (.conj cData30343 cData30359)

def cData30361 : TypedTerm cData30194 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData30362 : TypedTerm cData30194 cData11 :=
  (.snd cData30361)

def cData30363 : TypedTerm cData30194 cData10 :=
  (.snd cData30362)

def cData30364 : TypedTerm cData30194 cData5 :=
  (.fst cData30363)

def cData30365 : TypedTerm cData30194 cData4 :=
  (.fst cData30364)

def cData30366 : TypedTerm cData30194 cData4 :=
  (.star cData30365)

def cData30367 : TypedTerm cData30194 cData5 :=
  (.bound .zero)

def cData30368 : TypedTerm cData30194 cData4 :=
  (.fst cData30367)

def cData30369 : TypedTerm cData30194 cData4 :=
  (.mul cData30366 cData30368)

def cData30370 : TypedTerm cData30194 cData4 :=
  (.snd cData30364)

def cData30371 : TypedTerm cData30194 cData4 :=
  (.star cData30370)

def cData30372 : TypedTerm cData30194 cData4 :=
  (.snd cData30367)

def cData30373 : TypedTerm cData30194 cData4 :=
  (.mul cData30371 cData30372)

def cData30374 : TypedTerm cData30194 cData4 :=
  (.add cData30369 cData30373)

def cData30375 : TypedTerm cData30194 cData4 :=
  .zero

def cData30376 : TypedFormula cData30194 :=
  (.eq cData30374 cData30375)

def cData30377 : TypedTerm cData30194 cData4 :=
  (.mul cData30365 cData30372)

def cData30378 : TypedTerm cData30194 cData4 :=
  (.mul cData30370 cData30368)

def cData30379 : TypedTerm cData30194 cData4 :=
  (.neg cData30378)

def cData30380 : TypedTerm cData30194 cData4 :=
  (.add cData30377 cData30379)

def cData30381 : TypedTerm cData30194 cData4 :=
  (.fst cData30362)

def cData30382 : TypedFormula cData30194 :=
  (.eq cData30380 cData30381)

def cData30383 : TypedFormula cData30194 :=
  (.conj cData30376 cData30382)

def cData30384 : TypedTerm cData30194 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData30385 : TypedTerm cData30194 cData7 :=
  (.fst cData30384)

def cData30386 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30387 : TypedTerm cData30386 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData30388 : TypedTerm cData30386 cData7 :=
  (.fst cData30387)

def cData30389 : TypedTerm cData30386 cData11 :=
  (.snd cData30387)

def cData30390 : TypedTerm cData30386 cData10 :=
  (.snd cData30389)

def cData30391 : TypedTerm cData30386 cData5 :=
  (.fst cData30390)

def cData30392 : TypedTerm cData30386 cData4 :=
  (.fst cData30391)

def cData30393 : TypedTerm cData30386 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData30394 : TypedTerm cData30386 cData4 :=
  (.fst cData30393)

def cData30395 : TypedTerm cData30386 cData4 :=
  (.star cData30394)

def cData30396 : TypedTerm cData30386 cData4 :=
  (.mul cData30392 cData30395)

def cData30397 : TypedTerm cData30386 cData4 :=
  (.star cData30392)

def cData30398 : TypedTerm cData30386 cData4 :=
  (.mul cData30394 cData30397)

def cData30399 : TypedTerm cData30386 cData4 :=
  (.neg cData30398)

def cData30400 : TypedTerm cData30386 cData4 :=
  (.add cData30396 cData30399)

def cData30401 : TypedTerm cData30386 cData4 :=
  (.snd cData30391)

def cData30402 : TypedTerm cData30386 cData4 :=
  (.snd cData30393)

def cData30403 : TypedTerm cData30386 cData4 :=
  (.star cData30402)

def cData30404 : TypedTerm cData30386 cData4 :=
  (.mul cData30401 cData30403)

def cData30405 : TypedTerm cData30386 cData4 :=
  (.star cData30401)

def cData30406 : TypedTerm cData30386 cData4 :=
  (.mul cData30402 cData30405)

def cData30407 : TypedTerm cData30386 cData4 :=
  (.neg cData30406)

def cData30408 : TypedTerm cData30386 cData4 :=
  (.add cData30404 cData30407)

def cData30409 : TypedTerm cData30386 cData4 :=
  (.add cData30400 cData30408)

def cData30410 : TypedTerm cData30386 cData4 :=
  (.add cData30400 cData30409)

def cData30411 : TypedTerm cData30386 cData5 :=
  (.bound (.succ .zero))

def cData30412 : TypedTerm cData30386 cData4 :=
  (.fst cData30411)

def cData30413 : TypedTerm cData30386 cData4 :=
  (.mul cData30410 cData30412)

def cData30414 : TypedTerm cData30386 cData4 :=
  (.mul cData30392 cData30403)

def cData30415 : TypedTerm cData30386 cData4 :=
  (.mul cData30394 cData30405)

def cData30416 : TypedTerm cData30386 cData4 :=
  (.neg cData30415)

def cData30417 : TypedTerm cData30386 cData4 :=
  (.add cData30414 cData30416)

def cData30418 : TypedTerm cData30386 cData4 :=
  (.snd cData30411)

def cData30419 : TypedTerm cData30386 cData4 :=
  (.mul cData30417 cData30418)

def cData30420 : TypedTerm cData30386 cData4 :=
  (.add cData30413 cData30419)

def cData30421 : TypedTerm cData30386 cData4 :=
  (.mul cData30401 cData30395)

def cData30422 : TypedTerm cData30386 cData4 :=
  (.mul cData30402 cData30397)

def cData30423 : TypedTerm cData30386 cData4 :=
  (.neg cData30422)

def cData30424 : TypedTerm cData30386 cData4 :=
  (.add cData30421 cData30423)

def cData30425 : TypedTerm cData30386 cData4 :=
  (.mul cData30424 cData30412)

def cData30426 : TypedTerm cData30386 cData4 :=
  (.add cData30408 cData30409)

def cData30427 : TypedTerm cData30386 cData4 :=
  (.mul cData30426 cData30418)

def cData30428 : TypedTerm cData30386 cData4 :=
  (.add cData30425 cData30427)

def cData30429 : TypedTerm cData30386 cData5 :=
  (.pair cData30420 cData30428)

def cData30430 : TypedTerm cData30386 cData6 :=
  (.app cData30388 cData30429)

def cData30431 : TypedTerm cData30386 cData5 :=
  (.bound .zero)

def cData30432 : TypedTerm cData30386 cData4 :=
  (.fst cData30431)

def cData30433 : TypedTerm cData30386 cData4 :=
  (.mul cData30410 cData30432)

def cData30434 : TypedTerm cData30386 cData4 :=
  (.snd cData30431)

def cData30435 : TypedTerm cData30386 cData4 :=
  (.mul cData30417 cData30434)

def cData30436 : TypedTerm cData30386 cData4 :=
  (.add cData30433 cData30435)

def cData30437 : TypedTerm cData30386 cData4 :=
  (.mul cData30424 cData30432)

def cData30438 : TypedTerm cData30386 cData4 :=
  (.mul cData30426 cData30434)

def cData30439 : TypedTerm cData30386 cData4 :=
  (.add cData30437 cData30438)

def cData30440 : TypedTerm cData30386 cData5 :=
  (.pair cData30436 cData30439)

def cData30441 : TypedTerm cData30386 cData4 :=
  (.app cData30430 cData30440)

def cData30442 : TypedTerm cData30246 cData6 :=
  (.lam cData30441)

def cData30443 : TypedTerm cData30194 cData7 :=
  (.lam cData30442)

def cData30444 : TypedFormula cData30194 :=
  (.eq cData30385 cData30443)

def cData30445 : TypedTerm cData30194 cData12 :=
  (.snd cData30384)

def cData30446 : TypedTerm cData30194 cData7 :=
  (.fst cData30445)

def cData30447 : TypedFormula cData30194 :=
  (.eq cData30446 cData30385)

def cData30448 : TypedTerm cData30194 cData11 :=
  (.snd cData30445)

def cData30449 : TypedTerm cData30194 cData4 :=
  (.fst cData30448)

def cData30450 : TypedFormula cData30194 :=
  (.eq cData30449 cData30381)

def cData30451 : TypedTerm cData30194 cData10 :=
  (.snd cData30448)

def cData30452 : TypedTerm cData30194 cData5 :=
  (.fst cData30451)

def cData30453 : TypedTerm cData30194 cData4 :=
  (.star cData30368)

def cData30454 : TypedTerm cData30194 cData4 :=
  (.mul cData30365 cData30453)

def cData30455 : TypedTerm cData30194 cData4 :=
  (.mul cData30368 cData30366)

def cData30456 : TypedTerm cData30194 cData4 :=
  (.neg cData30455)

def cData30457 : TypedTerm cData30194 cData4 :=
  (.add cData30454 cData30456)

def cData30458 : TypedTerm cData30194 cData4 :=
  (.star cData30372)

def cData30459 : TypedTerm cData30194 cData4 :=
  (.mul cData30370 cData30458)

def cData30460 : TypedTerm cData30194 cData4 :=
  (.mul cData30372 cData30371)

def cData30461 : TypedTerm cData30194 cData4 :=
  (.neg cData30460)

def cData30462 : TypedTerm cData30194 cData4 :=
  (.add cData30459 cData30461)

def cData30463 : TypedTerm cData30194 cData4 :=
  (.add cData30457 cData30462)

def cData30464 : TypedTerm cData30194 cData4 :=
  (.add cData30457 cData30463)

def cData30465 : TypedTerm cData30194 cData4 :=
  (.mul cData30464 cData30365)

def cData30466 : TypedTerm cData30194 cData4 :=
  (.mul cData30365 cData30458)

def cData30467 : TypedTerm cData30194 cData4 :=
  (.mul cData30368 cData30371)

def cData30468 : TypedTerm cData30194 cData4 :=
  (.neg cData30467)

def cData30469 : TypedTerm cData30194 cData4 :=
  (.add cData30466 cData30468)

def cData30470 : TypedTerm cData30194 cData4 :=
  (.mul cData30469 cData30370)

def cData30471 : TypedTerm cData30194 cData4 :=
  (.add cData30465 cData30470)

def cData30472 : TypedTerm cData30194 cData4 :=
  (.mul cData30370 cData30453)

def cData30473 : TypedTerm cData30194 cData4 :=
  (.mul cData30372 cData30366)

def cData30474 : TypedTerm cData30194 cData4 :=
  (.neg cData30473)

def cData30475 : TypedTerm cData30194 cData4 :=
  (.add cData30472 cData30474)

def cData30476 : TypedTerm cData30194 cData4 :=
  (.mul cData30475 cData30365)

def cData30477 : TypedTerm cData30194 cData4 :=
  (.add cData30462 cData30463)

def cData30478 : TypedTerm cData30194 cData4 :=
  (.mul cData30477 cData30370)

def cData30479 : TypedTerm cData30194 cData4 :=
  (.add cData30476 cData30478)

def cData30480 : TypedTerm cData30194 cData5 :=
  (.pair cData30471 cData30479)

def cData30481 : TypedFormula cData30194 :=
  (.eq cData30452 cData30480)

def cData30482 : List Ty :=
  [cData8, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30483 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30484 : TypedTerm cData30483 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData30485 : TypedTerm cData30483 cData11 :=
  (.snd cData30484)

def cData30486 : TypedTerm cData30483 cData10 :=
  (.snd cData30485)

def cData30487 : TypedTerm cData30483 cData9 :=
  (.snd cData30486)

def cData30488 : TypedTerm cData30483 cData8 :=
  (.bound (.succ .zero))

def cData30489 : TypedTerm cData30483 cData6 :=
  (.app cData30487 cData30488)

def cData30490 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30491 : TypedTerm cData30490 cData16 :=
  (.bound (.succ .zero))

def cData30492 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30493 : TypedTerm cData30492 cData15 :=
  (.bound .zero)

def cData30494 : TypedTerm cData30492 cData4 :=
  (.fst cData30493)

def cData30495 : TypedTerm cData30492 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData30496 : TypedTerm cData30492 cData4 :=
  .one

def cData30497 : TypedTerm cData30492 cData5 :=
  (.bound (.succ .zero))

def cData30498 : TypedTerm cData30492 cData4 :=
  (.fst cData30497)

def cData30499 : TypedTerm cData30492 cData5 :=
  (.snd cData30493)

def cData30500 : TypedTerm cData30492 cData4 :=
  (.fst cData30499)

def cData30501 : TypedTerm cData30492 cData4 :=
  (.star cData30500)

def cData30502 : TypedTerm cData30492 cData4 :=
  (.mul cData30498 cData30501)

def cData30503 : TypedTerm cData30492 cData4 :=
  (.snd cData30497)

def cData30504 : TypedTerm cData30492 cData4 :=
  (.snd cData30499)

def cData30505 : TypedTerm cData30492 cData4 :=
  (.star cData30504)

def cData30506 : TypedTerm cData30492 cData4 :=
  (.mul cData30503 cData30505)

def cData30507 : TypedTerm cData30492 cData4 :=
  (.add cData30502 cData30506)

def cData30508 : TypedTerm cData30492 cData4 :=
  (.add cData30496 cData30507)

def cData30509 : TypedTerm cData30492 cData4 :=
  (.mul cData30508 cData30508)

def cData30510 : TypedTerm cData30492 cData4 :=
  (.mul cData30509 cData30508)

def cData30511 : TypedTerm cData30492 cData4 :=
  (.neg cData30507)

def cData30512 : TypedTerm cData30492 cData4 :=
  (.add cData30496 cData30511)

def cData30513 : TypedTerm cData30492 cData4 :=
  (.mul cData30512 cData30512)

def cData30514 : TypedTerm cData30492 cData4 :=
  (.mul cData30513 cData30512)

def cData30515 : TypedTerm cData30492 cData4 :=
  (.inv cData30514)

def cData30516 : TypedTerm cData30492 cData4 :=
  (.ite cData30495 cData30510 cData30515)

def cData30517 : TypedTerm cData30492 cData4 :=
  (.mul cData30494 cData30516)

def cData30518 : TypedTerm cData30490 cData4 :=
  (.sum cData30491 cData30517)

def cData30519 : TypedTerm cData30483 cData6 :=
  (.lam cData30518)

def cData30520 : TypedFormula cData30483 :=
  (.eq cData30489 cData30519)

def cData30521 : TypedTerm cData30483 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData30522 : TypedTerm cData30483 cData12 :=
  (.snd cData30521)

def cData30523 : TypedTerm cData30483 cData11 :=
  (.snd cData30522)

def cData30524 : TypedTerm cData30483 cData10 :=
  (.snd cData30523)

def cData30525 : TypedTerm cData30483 cData9 :=
  (.snd cData30524)

def cData30526 : TypedTerm cData30483 cData6 :=
  (.app cData30525 cData30488)

def cData30527 : TypedTerm cData30492 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData30528 : TypedTerm cData30492 cData11 :=
  (.snd cData30527)

def cData30529 : TypedTerm cData30492 cData10 :=
  (.snd cData30528)

def cData30530 : TypedTerm cData30492 cData5 :=
  (.fst cData30529)

def cData30531 : TypedTerm cData30492 cData4 :=
  (.fst cData30530)

def cData30532 : TypedTerm cData30492 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData30533 : TypedTerm cData30492 cData4 :=
  (.fst cData30532)

def cData30534 : TypedTerm cData30492 cData4 :=
  (.star cData30533)

def cData30535 : TypedTerm cData30492 cData4 :=
  (.mul cData30531 cData30534)

def cData30536 : TypedTerm cData30492 cData4 :=
  (.star cData30531)

def cData30537 : TypedTerm cData30492 cData4 :=
  (.mul cData30533 cData30536)

def cData30538 : TypedTerm cData30492 cData4 :=
  (.neg cData30537)

def cData30539 : TypedTerm cData30492 cData4 :=
  (.add cData30535 cData30538)

def cData30540 : TypedTerm cData30492 cData4 :=
  (.snd cData30530)

def cData30541 : TypedTerm cData30492 cData4 :=
  (.snd cData30532)

def cData30542 : TypedTerm cData30492 cData4 :=
  (.star cData30541)

def cData30543 : TypedTerm cData30492 cData4 :=
  (.mul cData30540 cData30542)

def cData30544 : TypedTerm cData30492 cData4 :=
  (.star cData30540)

def cData30545 : TypedTerm cData30492 cData4 :=
  (.mul cData30541 cData30544)

def cData30546 : TypedTerm cData30492 cData4 :=
  (.neg cData30545)

def cData30547 : TypedTerm cData30492 cData4 :=
  (.add cData30543 cData30546)

def cData30548 : TypedTerm cData30492 cData4 :=
  (.add cData30539 cData30547)

def cData30549 : TypedTerm cData30492 cData4 :=
  (.add cData30539 cData30548)

def cData30550 : TypedTerm cData30492 cData4 :=
  (.mul cData30549 cData30500)

def cData30551 : TypedTerm cData30492 cData4 :=
  (.mul cData30531 cData30542)

def cData30552 : TypedTerm cData30492 cData4 :=
  (.mul cData30533 cData30544)

def cData30553 : TypedTerm cData30492 cData4 :=
  (.neg cData30552)

def cData30554 : TypedTerm cData30492 cData4 :=
  (.add cData30551 cData30553)

def cData30555 : TypedTerm cData30492 cData4 :=
  (.mul cData30554 cData30504)

def cData30556 : TypedTerm cData30492 cData4 :=
  (.add cData30550 cData30555)

def cData30557 : TypedTerm cData30492 cData4 :=
  (.mul cData30540 cData30534)

def cData30558 : TypedTerm cData30492 cData4 :=
  (.mul cData30541 cData30536)

def cData30559 : TypedTerm cData30492 cData4 :=
  (.neg cData30558)

def cData30560 : TypedTerm cData30492 cData4 :=
  (.add cData30557 cData30559)

def cData30561 : TypedTerm cData30492 cData4 :=
  (.mul cData30560 cData30500)

def cData30562 : TypedTerm cData30492 cData4 :=
  (.add cData30547 cData30548)

def cData30563 : TypedTerm cData30492 cData4 :=
  (.mul cData30562 cData30504)

def cData30564 : TypedTerm cData30492 cData4 :=
  (.add cData30561 cData30563)

def cData30565 : TypedTerm cData30492 cData5 :=
  (.pair cData30556 cData30564)

def cData30566 : TypedTerm cData30492 cData4 :=
  (.fst cData30565)

def cData30567 : TypedTerm cData30492 cData4 :=
  (.star cData30566)

def cData30568 : TypedTerm cData30492 cData4 :=
  (.mul cData30498 cData30567)

def cData30569 : TypedTerm cData30492 cData4 :=
  (.snd cData30565)

def cData30570 : TypedTerm cData30492 cData4 :=
  (.star cData30569)

def cData30571 : TypedTerm cData30492 cData4 :=
  (.mul cData30503 cData30570)

def cData30572 : TypedTerm cData30492 cData4 :=
  (.add cData30568 cData30571)

def cData30573 : TypedTerm cData30492 cData4 :=
  (.add cData30496 cData30572)

def cData30574 : TypedTerm cData30492 cData4 :=
  (.mul cData30573 cData30573)

def cData30575 : TypedTerm cData30492 cData4 :=
  (.mul cData30574 cData30573)

def cData30576 : TypedTerm cData30492 cData4 :=
  (.neg cData30572)

def cData30577 : TypedTerm cData30492 cData4 :=
  (.add cData30496 cData30576)

def cData30578 : TypedTerm cData30492 cData4 :=
  (.mul cData30577 cData30577)

def cData30579 : TypedTerm cData30492 cData4 :=
  (.mul cData30578 cData30577)

def cData30580 : TypedTerm cData30492 cData4 :=
  (.inv cData30579)

def cData30581 : TypedTerm cData30492 cData4 :=
  (.ite cData30495 cData30575 cData30580)

def cData30582 : TypedTerm cData30492 cData4 :=
  (.mul cData30494 cData30581)

def cData30583 : TypedTerm cData30490 cData4 :=
  (.sum cData30491 cData30582)

def cData30584 : TypedTerm cData30483 cData6 :=
  (.lam cData30583)

def cData30585 : TypedFormula cData30483 :=
  (.eq cData30526 cData30584)

def cData30586 : TypedFormula cData30483 :=
  (.imp cData30520 cData30585)

def cData30587 : TypedFormula cData30482 :=
  (.all cData16 cData30586)

def cData30588 : TypedFormula cData30194 :=
  (.all cData8 cData30587)

def cData30589 : TypedFormula cData30194 :=
  (.conj cData30481 cData30588)

def cData30590 : TypedFormula cData30194 :=
  (.conj cData30450 cData30589)

def cData30591 : TypedFormula cData30194 :=
  (.conj cData30447 cData30590)

def cData30592 : TypedFormula cData30194 :=
  (.conj cData30444 cData30591)

def cData30593 : TypedFormula cData30194 :=
  (.conj cData30383 cData30592)

def cData30594 : TypedFormula cData28797 :=
  (.ex cData5 cData30593)

def cData30595 : TypedFormula cData28797 :=
  (.conj cData30360 cData30594)

def cData30596 : TypedFormula cData28797 :=
  (.conj cData30336 cData30595)

def cData30597 : TypedTerm cData28797 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData30598 : TypedTerm cData28797 cData4 :=
  (.fst cData30597)

def cData30599 : TypedTerm cData28797 cData4 :=
  (.mul cData30352 cData30598)

def cData30600 : TypedTerm cData28797 cData4 :=
  (.snd cData30597)

def cData30601 : TypedTerm cData28797 cData4 :=
  (.mul cData30355 cData30600)

def cData30602 : TypedTerm cData28797 cData4 :=
  (.add cData30599 cData30601)

def cData30603 : TypedFormula cData28797 :=
  (.eq cData30602 cData30236)

def cData30604 : TypedTerm cData28797 cData4 :=
  (.mul cData30351 cData30600)

def cData30605 : TypedTerm cData28797 cData4 :=
  (.mul cData30354 cData30598)

def cData30606 : TypedTerm cData28797 cData4 :=
  (.neg cData30605)

def cData30607 : TypedTerm cData28797 cData4 :=
  (.add cData30604 cData30606)

def cData30608 : TypedFormula cData28797 :=
  (.eq cData30607 cData30345)

def cData30609 : TypedFormula cData28797 :=
  (.conj cData30603 cData30608)

def cData30610 : TypedTerm cData30194 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30611 : TypedFormula cData30194 :=
  (.eq cData30367 cData30610)

def cData30612 : TypedFormula cData30194 :=
  (.imp cData30383 cData30611)

def cData30613 : TypedFormula cData28797 :=
  (.all cData5 cData30612)

def cData30614 : TypedFormula cData28797 :=
  (.conj cData30609 cData30613)

def cData30615 : TypedTerm cData30283 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData30616 : TypedTerm cData30283 cData11 :=
  (.snd cData30615)

def cData30617 : TypedTerm cData30283 cData10 :=
  (.snd cData30616)

def cData30618 : TypedTerm cData30283 cData9 :=
  (.snd cData30617)

def cData30619 : TypedTerm cData30283 cData6 :=
  (.app cData30618 cData30288)

def cData30620 : TypedFormula cData30283 :=
  (.eq cData30619 cData30333)

def cData30621 : TypedFormula cData30282 :=
  (.ex cData16 cData30620)

def cData30622 : TypedFormula cData28797 :=
  (.all cData8 cData30621)

def cData30623 : TypedFormula cData28797 :=
  (.conj cData30622 cData30360)

def cData30624 : List (TypedFormula cData28797) :=
  [cData30224, cData30244, cData30281, cData30322, cData30596, cData30614, cData30623]

def cData30625 : TypedTerm cData28798 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData30626 : TypedTerm cData28798 cData11 :=
  (.snd cData30625)

def cData30627 : TypedTerm cData28798 cData10 :=
  (.snd cData30626)

def cData30628 : TypedTerm cData28798 cData9 :=
  (.snd cData30627)

def cData30629 : TypedTerm cData28798 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData30630 : TypedTerm cData28798 cData6 :=
  (.app cData30628 cData30629)

def cData30631 : TypedTerm cData28799 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData30632 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30633 : TypedTerm cData30632 cData15 :=
  (.bound .zero)

def cData30634 : TypedTerm cData30632 cData4 :=
  (.fst cData30633)

def cData30635 : TypedTerm cData30632 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30636 : TypedTerm cData30632 cData4 :=
  .one

def cData30637 : TypedTerm cData30632 cData5 :=
  (.bound (.succ .zero))

def cData30638 : TypedTerm cData30632 cData4 :=
  (.fst cData30637)

def cData30639 : TypedTerm cData30632 cData5 :=
  (.snd cData30633)

def cData30640 : TypedTerm cData30632 cData4 :=
  (.fst cData30639)

def cData30641 : TypedTerm cData30632 cData4 :=
  (.star cData30640)

def cData30642 : TypedTerm cData30632 cData4 :=
  (.mul cData30638 cData30641)

def cData30643 : TypedTerm cData30632 cData4 :=
  (.snd cData30637)

def cData30644 : TypedTerm cData30632 cData4 :=
  (.snd cData30639)

def cData30645 : TypedTerm cData30632 cData4 :=
  (.star cData30644)

def cData30646 : TypedTerm cData30632 cData4 :=
  (.mul cData30643 cData30645)

def cData30647 : TypedTerm cData30632 cData4 :=
  (.add cData30642 cData30646)

def cData30648 : TypedTerm cData30632 cData4 :=
  (.add cData30636 cData30647)

def cData30649 : TypedTerm cData30632 cData4 :=
  (.mul cData30648 cData30648)

def cData30650 : TypedTerm cData30632 cData4 :=
  (.mul cData30649 cData30648)

def cData30651 : TypedTerm cData30632 cData4 :=
  (.neg cData30647)

def cData30652 : TypedTerm cData30632 cData4 :=
  (.add cData30636 cData30651)

def cData30653 : TypedTerm cData30632 cData4 :=
  (.mul cData30652 cData30652)

def cData30654 : TypedTerm cData30632 cData4 :=
  (.mul cData30653 cData30652)

def cData30655 : TypedTerm cData30632 cData4 :=
  (.inv cData30654)

def cData30656 : TypedTerm cData30632 cData4 :=
  (.ite cData30635 cData30650 cData30655)

def cData30657 : TypedTerm cData30632 cData4 :=
  (.mul cData30634 cData30656)

def cData30658 : TypedTerm cData28799 cData4 :=
  (.sum cData30631 cData30657)

def cData30659 : TypedTerm cData28798 cData6 :=
  (.lam cData30658)

def cData30660 : TypedFormula cData28798 :=
  (.eq cData30630 cData30659)

def cData30661 : TypedTerm cData28798 cData5 :=
  (.fst cData30627)

def cData30662 : TypedTerm cData28798 cData4 :=
  (.fst cData30661)

def cData30663 : TypedTerm cData28798 cData4 :=
  (.star cData30662)

def cData30664 : TypedTerm cData28798 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData30665 : TypedTerm cData28798 cData4 :=
  (.fst cData30664)

def cData30666 : TypedTerm cData28798 cData4 :=
  (.mul cData30663 cData30665)

def cData30667 : TypedTerm cData28798 cData4 :=
  (.snd cData30661)

def cData30668 : TypedTerm cData28798 cData4 :=
  (.star cData30667)

def cData30669 : TypedTerm cData28798 cData4 :=
  (.snd cData30664)

def cData30670 : TypedTerm cData28798 cData4 :=
  (.mul cData30668 cData30669)

def cData30671 : TypedTerm cData28798 cData4 :=
  (.add cData30666 cData30670)

def cData30672 : TypedTerm cData28798 cData4 :=
  .zero

def cData30673 : TypedFormula cData28798 :=
  (.eq cData30671 cData30672)

def cData30674 : TypedTerm cData28798 cData4 :=
  (.mul cData30662 cData30669)

def cData30675 : TypedTerm cData28798 cData4 :=
  (.mul cData30667 cData30665)

def cData30676 : TypedTerm cData28798 cData4 :=
  (.neg cData30675)

def cData30677 : TypedTerm cData28798 cData4 :=
  (.add cData30674 cData30676)

def cData30678 : TypedTerm cData28798 cData4 :=
  (.fst cData30626)

def cData30679 : TypedFormula cData28798 :=
  (.eq cData30677 cData30678)

def cData30680 : TypedFormula cData28798 :=
  (.conj cData30673 cData30679)

def cData30681 : TypedTerm cData28798 cData7 :=
  (.fst cData30625)

def cData30682 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30683 : TypedTerm cData30682 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30684 : TypedTerm cData30682 cData4 :=
  .one

def cData30685 : TypedTerm cData30682 cData5 :=
  (.bound (.succ .zero))

def cData30686 : TypedTerm cData30682 cData4 :=
  (.fst cData30685)

def cData30687 : TypedTerm cData30682 cData5 :=
  (.bound .zero)

def cData30688 : TypedTerm cData30682 cData4 :=
  (.fst cData30687)

def cData30689 : TypedTerm cData30682 cData4 :=
  (.star cData30688)

def cData30690 : TypedTerm cData30682 cData4 :=
  (.mul cData30686 cData30689)

def cData30691 : TypedTerm cData30682 cData4 :=
  (.snd cData30685)

def cData30692 : TypedTerm cData30682 cData4 :=
  (.snd cData30687)

def cData30693 : TypedTerm cData30682 cData4 :=
  (.star cData30692)

def cData30694 : TypedTerm cData30682 cData4 :=
  (.mul cData30691 cData30693)

def cData30695 : TypedTerm cData30682 cData4 :=
  (.add cData30690 cData30694)

def cData30696 : TypedTerm cData30682 cData4 :=
  (.add cData30684 cData30695)

def cData30697 : TypedTerm cData30682 cData4 :=
  (.mul cData30696 cData30696)

def cData30698 : TypedTerm cData30682 cData4 :=
  (.mul cData30697 cData30696)

def cData30699 : TypedTerm cData30682 cData4 :=
  (.neg cData30695)

def cData30700 : TypedTerm cData30682 cData4 :=
  (.add cData30684 cData30699)

def cData30701 : TypedTerm cData30682 cData4 :=
  (.mul cData30700 cData30700)

def cData30702 : TypedTerm cData30682 cData4 :=
  (.mul cData30701 cData30700)

def cData30703 : TypedTerm cData30682 cData4 :=
  (.inv cData30702)

def cData30704 : TypedTerm cData30682 cData4 :=
  (.ite cData30683 cData30698 cData30703)

def cData30705 : TypedTerm cData28799 cData6 :=
  (.lam cData30704)

def cData30706 : TypedTerm cData28798 cData7 :=
  (.lam cData30705)

def cData30707 : TypedFormula cData28798 :=
  (.eq cData30681 cData30706)

def cData30708 : TypedTerm cData28798 cData4 :=
  (.star cData30678)

def cData30709 : TypedTerm cData28798 cData4 :=
  (.mul cData30708 cData30678)

def cData30710 : TypedTerm cData28798 cData4 :=
  .one

def cData30711 : TypedFormula cData28798 :=
  (.eq cData30709 cData30710)

def cData30712 : TypedTerm cData28798 cData4 :=
  (.mul cData30663 cData30662)

def cData30713 : TypedTerm cData28798 cData4 :=
  (.mul cData30668 cData30667)

def cData30714 : TypedTerm cData28798 cData4 :=
  (.add cData30712 cData30713)

def cData30715 : TypedFormula cData28798 :=
  (.eq cData30714 cData30710)

def cData30716 : TypedFormula cData28798 :=
  (.conj cData30711 cData30715)

def cData30717 : TypedFormula cData28798 :=
  (.conj cData30707 cData30716)

def cData30718 : List Ty :=
  [cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30719 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30720 : TypedTerm cData30719 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData30721 : TypedTerm cData30719 cData11 :=
  (.snd cData30720)

def cData30722 : TypedTerm cData30719 cData10 :=
  (.snd cData30721)

def cData30723 : TypedTerm cData30719 cData9 :=
  (.snd cData30722)

def cData30724 : TypedTerm cData30719 cData8 :=
  (.bound (.succ .zero))

def cData30725 : TypedTerm cData30719 cData6 :=
  (.app cData30723 cData30724)

def cData30726 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30727 : TypedTerm cData30726 cData16 :=
  (.bound (.succ .zero))

def cData30728 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30729 : TypedTerm cData30728 cData15 :=
  (.bound .zero)

def cData30730 : TypedTerm cData30728 cData4 :=
  (.fst cData30729)

def cData30731 : TypedTerm cData30728 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData30732 : TypedTerm cData30728 cData4 :=
  .one

def cData30733 : TypedTerm cData30728 cData5 :=
  (.bound (.succ .zero))

def cData30734 : TypedTerm cData30728 cData4 :=
  (.fst cData30733)

def cData30735 : TypedTerm cData30728 cData5 :=
  (.snd cData30729)

def cData30736 : TypedTerm cData30728 cData4 :=
  (.fst cData30735)

def cData30737 : TypedTerm cData30728 cData4 :=
  (.star cData30736)

def cData30738 : TypedTerm cData30728 cData4 :=
  (.mul cData30734 cData30737)

def cData30739 : TypedTerm cData30728 cData4 :=
  (.snd cData30733)

def cData30740 : TypedTerm cData30728 cData4 :=
  (.snd cData30735)

def cData30741 : TypedTerm cData30728 cData4 :=
  (.star cData30740)

def cData30742 : TypedTerm cData30728 cData4 :=
  (.mul cData30739 cData30741)

def cData30743 : TypedTerm cData30728 cData4 :=
  (.add cData30738 cData30742)

def cData30744 : TypedTerm cData30728 cData4 :=
  (.add cData30732 cData30743)

def cData30745 : TypedTerm cData30728 cData4 :=
  (.mul cData30744 cData30744)

def cData30746 : TypedTerm cData30728 cData4 :=
  (.mul cData30745 cData30744)

def cData30747 : TypedTerm cData30728 cData4 :=
  (.neg cData30743)

def cData30748 : TypedTerm cData30728 cData4 :=
  (.add cData30732 cData30747)

def cData30749 : TypedTerm cData30728 cData4 :=
  (.mul cData30748 cData30748)

def cData30750 : TypedTerm cData30728 cData4 :=
  (.mul cData30749 cData30748)

def cData30751 : TypedTerm cData30728 cData4 :=
  (.inv cData30750)

def cData30752 : TypedTerm cData30728 cData4 :=
  (.ite cData30731 cData30746 cData30751)

def cData30753 : TypedTerm cData30728 cData4 :=
  (.mul cData30730 cData30752)

def cData30754 : TypedTerm cData30726 cData4 :=
  (.sum cData30727 cData30753)

def cData30755 : TypedTerm cData30719 cData6 :=
  (.lam cData30754)

def cData30756 : TypedFormula cData30719 :=
  (.eq cData30725 cData30755)

def cData30757 : TypedFormula cData30718 :=
  (.ex cData16 cData30756)

def cData30758 : TypedFormula cData28798 :=
  (.all cData8 cData30757)

def cData30759 : TypedTerm cData30719 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData30760 : TypedTerm cData30719 cData12 :=
  (.snd cData30759)

def cData30761 : TypedTerm cData30719 cData11 :=
  (.snd cData30760)

def cData30762 : TypedTerm cData30719 cData10 :=
  (.snd cData30761)

def cData30763 : TypedTerm cData30719 cData9 :=
  (.snd cData30762)

def cData30764 : TypedTerm cData30719 cData6 :=
  (.app cData30763 cData30724)

def cData30765 : TypedTerm cData30728 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData30766 : TypedTerm cData30728 cData4 :=
  (.ite cData30765 cData30746 cData30751)

def cData30767 : TypedTerm cData30728 cData4 :=
  (.mul cData30730 cData30766)

def cData30768 : TypedTerm cData30726 cData4 :=
  (.sum cData30727 cData30767)

def cData30769 : TypedTerm cData30719 cData6 :=
  (.lam cData30768)

def cData30770 : TypedFormula cData30719 :=
  (.eq cData30764 cData30769)

def cData30771 : TypedFormula cData30718 :=
  (.ex cData16 cData30770)

def cData30772 : TypedFormula cData28798 :=
  (.all cData8 cData30771)

def cData30773 : TypedTerm cData28798 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData30774 : TypedTerm cData28798 cData7 :=
  (.fst cData30773)

def cData30775 : TypedTerm cData30682 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData30776 : TypedTerm cData30682 cData4 :=
  (.ite cData30775 cData30698 cData30703)

def cData30777 : TypedTerm cData28799 cData6 :=
  (.lam cData30776)

def cData30778 : TypedTerm cData28798 cData7 :=
  (.lam cData30777)

def cData30779 : TypedFormula cData28798 :=
  (.eq cData30774 cData30778)

def cData30780 : TypedTerm cData28798 cData11 :=
  (.snd cData30773)

def cData30781 : TypedTerm cData28798 cData4 :=
  (.fst cData30780)

def cData30782 : TypedTerm cData28798 cData4 :=
  (.star cData30781)

def cData30783 : TypedTerm cData28798 cData4 :=
  (.mul cData30782 cData30781)

def cData30784 : TypedFormula cData28798 :=
  (.eq cData30783 cData30710)

def cData30785 : TypedTerm cData28798 cData10 :=
  (.snd cData30780)

def cData30786 : TypedTerm cData28798 cData5 :=
  (.fst cData30785)

def cData30787 : TypedTerm cData28798 cData4 :=
  (.fst cData30786)

def cData30788 : TypedTerm cData28798 cData4 :=
  (.star cData30787)

def cData30789 : TypedTerm cData28798 cData4 :=
  (.mul cData30788 cData30787)

def cData30790 : TypedTerm cData28798 cData4 :=
  (.snd cData30786)

def cData30791 : TypedTerm cData28798 cData4 :=
  (.star cData30790)

def cData30792 : TypedTerm cData28798 cData4 :=
  (.mul cData30791 cData30790)

def cData30793 : TypedTerm cData28798 cData4 :=
  (.add cData30789 cData30792)

def cData30794 : TypedFormula cData28798 :=
  (.eq cData30793 cData30710)

def cData30795 : TypedFormula cData28798 :=
  (.conj cData30784 cData30794)

def cData30796 : TypedFormula cData28798 :=
  (.conj cData30779 cData30795)

def cData30797 : TypedTerm cData28799 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData30798 : TypedTerm cData28799 cData11 :=
  (.snd cData30797)

def cData30799 : TypedTerm cData28799 cData10 :=
  (.snd cData30798)

def cData30800 : TypedTerm cData28799 cData5 :=
  (.fst cData30799)

def cData30801 : TypedTerm cData28799 cData4 :=
  (.fst cData30800)

def cData30802 : TypedTerm cData28799 cData4 :=
  (.star cData30801)

def cData30803 : TypedTerm cData28799 cData5 :=
  (.bound .zero)

def cData30804 : TypedTerm cData28799 cData4 :=
  (.fst cData30803)

def cData30805 : TypedTerm cData28799 cData4 :=
  (.mul cData30802 cData30804)

def cData30806 : TypedTerm cData28799 cData4 :=
  (.snd cData30800)

def cData30807 : TypedTerm cData28799 cData4 :=
  (.star cData30806)

def cData30808 : TypedTerm cData28799 cData4 :=
  (.snd cData30803)

def cData30809 : TypedTerm cData28799 cData4 :=
  (.mul cData30807 cData30808)

def cData30810 : TypedTerm cData28799 cData4 :=
  (.add cData30805 cData30809)

def cData30811 : TypedTerm cData28799 cData4 :=
  .zero

def cData30812 : TypedFormula cData28799 :=
  (.eq cData30810 cData30811)

def cData30813 : TypedTerm cData28799 cData4 :=
  (.mul cData30801 cData30808)

def cData30814 : TypedTerm cData28799 cData4 :=
  (.mul cData30806 cData30804)

def cData30815 : TypedTerm cData28799 cData4 :=
  (.neg cData30814)

def cData30816 : TypedTerm cData28799 cData4 :=
  (.add cData30813 cData30815)

def cData30817 : TypedTerm cData28799 cData4 :=
  (.fst cData30798)

def cData30818 : TypedFormula cData28799 :=
  (.eq cData30816 cData30817)

def cData30819 : TypedFormula cData28799 :=
  (.conj cData30812 cData30818)

def cData30820 : TypedTerm cData28799 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData30821 : TypedTerm cData28799 cData7 :=
  (.fst cData30820)

def cData30822 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30823 : TypedTerm cData30822 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData30824 : TypedTerm cData30822 cData7 :=
  (.fst cData30823)

def cData30825 : TypedTerm cData30822 cData11 :=
  (.snd cData30823)

def cData30826 : TypedTerm cData30822 cData10 :=
  (.snd cData30825)

def cData30827 : TypedTerm cData30822 cData5 :=
  (.fst cData30826)

def cData30828 : TypedTerm cData30822 cData4 :=
  (.fst cData30827)

def cData30829 : TypedTerm cData30822 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData30830 : TypedTerm cData30822 cData4 :=
  (.fst cData30829)

def cData30831 : TypedTerm cData30822 cData4 :=
  (.star cData30830)

def cData30832 : TypedTerm cData30822 cData4 :=
  (.mul cData30828 cData30831)

def cData30833 : TypedTerm cData30822 cData4 :=
  (.star cData30828)

def cData30834 : TypedTerm cData30822 cData4 :=
  (.mul cData30830 cData30833)

def cData30835 : TypedTerm cData30822 cData4 :=
  (.neg cData30834)

def cData30836 : TypedTerm cData30822 cData4 :=
  (.add cData30832 cData30835)

def cData30837 : TypedTerm cData30822 cData4 :=
  (.snd cData30827)

def cData30838 : TypedTerm cData30822 cData4 :=
  (.snd cData30829)

def cData30839 : TypedTerm cData30822 cData4 :=
  (.star cData30838)

def cData30840 : TypedTerm cData30822 cData4 :=
  (.mul cData30837 cData30839)

def cData30841 : TypedTerm cData30822 cData4 :=
  (.star cData30837)

def cData30842 : TypedTerm cData30822 cData4 :=
  (.mul cData30838 cData30841)

def cData30843 : TypedTerm cData30822 cData4 :=
  (.neg cData30842)

def cData30844 : TypedTerm cData30822 cData4 :=
  (.add cData30840 cData30843)

def cData30845 : TypedTerm cData30822 cData4 :=
  (.add cData30836 cData30844)

def cData30846 : TypedTerm cData30822 cData4 :=
  (.add cData30836 cData30845)

def cData30847 : TypedTerm cData30822 cData5 :=
  (.bound (.succ .zero))

def cData30848 : TypedTerm cData30822 cData4 :=
  (.fst cData30847)

def cData30849 : TypedTerm cData30822 cData4 :=
  (.mul cData30846 cData30848)

def cData30850 : TypedTerm cData30822 cData4 :=
  (.mul cData30828 cData30839)

def cData30851 : TypedTerm cData30822 cData4 :=
  (.mul cData30830 cData30841)

def cData30852 : TypedTerm cData30822 cData4 :=
  (.neg cData30851)

def cData30853 : TypedTerm cData30822 cData4 :=
  (.add cData30850 cData30852)

def cData30854 : TypedTerm cData30822 cData4 :=
  (.snd cData30847)

def cData30855 : TypedTerm cData30822 cData4 :=
  (.mul cData30853 cData30854)

def cData30856 : TypedTerm cData30822 cData4 :=
  (.add cData30849 cData30855)

def cData30857 : TypedTerm cData30822 cData4 :=
  (.mul cData30837 cData30831)

def cData30858 : TypedTerm cData30822 cData4 :=
  (.mul cData30838 cData30833)

def cData30859 : TypedTerm cData30822 cData4 :=
  (.neg cData30858)

def cData30860 : TypedTerm cData30822 cData4 :=
  (.add cData30857 cData30859)

def cData30861 : TypedTerm cData30822 cData4 :=
  (.mul cData30860 cData30848)

def cData30862 : TypedTerm cData30822 cData4 :=
  (.add cData30844 cData30845)

def cData30863 : TypedTerm cData30822 cData4 :=
  (.mul cData30862 cData30854)

def cData30864 : TypedTerm cData30822 cData4 :=
  (.add cData30861 cData30863)

def cData30865 : TypedTerm cData30822 cData5 :=
  (.pair cData30856 cData30864)

def cData30866 : TypedTerm cData30822 cData6 :=
  (.app cData30824 cData30865)

def cData30867 : TypedTerm cData30822 cData5 :=
  (.bound .zero)

def cData30868 : TypedTerm cData30822 cData4 :=
  (.fst cData30867)

def cData30869 : TypedTerm cData30822 cData4 :=
  (.mul cData30846 cData30868)

def cData30870 : TypedTerm cData30822 cData4 :=
  (.snd cData30867)

def cData30871 : TypedTerm cData30822 cData4 :=
  (.mul cData30853 cData30870)

def cData30872 : TypedTerm cData30822 cData4 :=
  (.add cData30869 cData30871)

def cData30873 : TypedTerm cData30822 cData4 :=
  (.mul cData30860 cData30868)

def cData30874 : TypedTerm cData30822 cData4 :=
  (.mul cData30862 cData30870)

def cData30875 : TypedTerm cData30822 cData4 :=
  (.add cData30873 cData30874)

def cData30876 : TypedTerm cData30822 cData5 :=
  (.pair cData30872 cData30875)

def cData30877 : TypedTerm cData30822 cData4 :=
  (.app cData30866 cData30876)

def cData30878 : TypedTerm cData30682 cData6 :=
  (.lam cData30877)

def cData30879 : TypedTerm cData28799 cData7 :=
  (.lam cData30878)

def cData30880 : TypedFormula cData28799 :=
  (.eq cData30821 cData30879)

def cData30881 : TypedTerm cData28799 cData12 :=
  (.snd cData30820)

def cData30882 : TypedTerm cData28799 cData7 :=
  (.fst cData30881)

def cData30883 : TypedFormula cData28799 :=
  (.eq cData30882 cData30821)

def cData30884 : TypedTerm cData28799 cData11 :=
  (.snd cData30881)

def cData30885 : TypedTerm cData28799 cData4 :=
  (.fst cData30884)

def cData30886 : TypedFormula cData28799 :=
  (.eq cData30885 cData30817)

def cData30887 : TypedTerm cData28799 cData10 :=
  (.snd cData30884)

def cData30888 : TypedTerm cData28799 cData5 :=
  (.fst cData30887)

def cData30889 : TypedTerm cData28799 cData4 :=
  (.star cData30804)

def cData30890 : TypedTerm cData28799 cData4 :=
  (.mul cData30801 cData30889)

def cData30891 : TypedTerm cData28799 cData4 :=
  (.mul cData30804 cData30802)

def cData30892 : TypedTerm cData28799 cData4 :=
  (.neg cData30891)

def cData30893 : TypedTerm cData28799 cData4 :=
  (.add cData30890 cData30892)

def cData30894 : TypedTerm cData28799 cData4 :=
  (.star cData30808)

def cData30895 : TypedTerm cData28799 cData4 :=
  (.mul cData30806 cData30894)

def cData30896 : TypedTerm cData28799 cData4 :=
  (.mul cData30808 cData30807)

def cData30897 : TypedTerm cData28799 cData4 :=
  (.neg cData30896)

def cData30898 : TypedTerm cData28799 cData4 :=
  (.add cData30895 cData30897)

def cData30899 : TypedTerm cData28799 cData4 :=
  (.add cData30893 cData30898)

def cData30900 : TypedTerm cData28799 cData4 :=
  (.add cData30893 cData30899)

def cData30901 : TypedTerm cData28799 cData4 :=
  (.mul cData30900 cData30801)

def cData30902 : TypedTerm cData28799 cData4 :=
  (.mul cData30801 cData30894)

def cData30903 : TypedTerm cData28799 cData4 :=
  (.mul cData30804 cData30807)

def cData30904 : TypedTerm cData28799 cData4 :=
  (.neg cData30903)

def cData30905 : TypedTerm cData28799 cData4 :=
  (.add cData30902 cData30904)

def cData30906 : TypedTerm cData28799 cData4 :=
  (.mul cData30905 cData30806)

def cData30907 : TypedTerm cData28799 cData4 :=
  (.add cData30901 cData30906)

def cData30908 : TypedTerm cData28799 cData4 :=
  (.mul cData30806 cData30889)

def cData30909 : TypedTerm cData28799 cData4 :=
  (.mul cData30808 cData30802)

def cData30910 : TypedTerm cData28799 cData4 :=
  (.neg cData30909)

def cData30911 : TypedTerm cData28799 cData4 :=
  (.add cData30908 cData30910)

def cData30912 : TypedTerm cData28799 cData4 :=
  (.mul cData30911 cData30801)

def cData30913 : TypedTerm cData28799 cData4 :=
  (.add cData30898 cData30899)

def cData30914 : TypedTerm cData28799 cData4 :=
  (.mul cData30913 cData30806)

def cData30915 : TypedTerm cData28799 cData4 :=
  (.add cData30912 cData30914)

def cData30916 : TypedTerm cData28799 cData5 :=
  (.pair cData30907 cData30915)

def cData30917 : TypedFormula cData28799 :=
  (.eq cData30888 cData30916)

def cData30918 : List Ty :=
  [cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30919 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30920 : TypedTerm cData30919 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData30921 : TypedTerm cData30919 cData11 :=
  (.snd cData30920)

def cData30922 : TypedTerm cData30919 cData10 :=
  (.snd cData30921)

def cData30923 : TypedTerm cData30919 cData9 :=
  (.snd cData30922)

def cData30924 : TypedTerm cData30919 cData8 :=
  (.bound (.succ .zero))

def cData30925 : TypedTerm cData30919 cData6 :=
  (.app cData30923 cData30924)

def cData30926 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30927 : TypedTerm cData30926 cData16 :=
  (.bound (.succ .zero))

def cData30928 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData30929 : TypedTerm cData30928 cData15 :=
  (.bound .zero)

def cData30930 : TypedTerm cData30928 cData4 :=
  (.fst cData30929)

def cData30931 : TypedTerm cData30928 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData30932 : TypedTerm cData30928 cData4 :=
  .one

def cData30933 : TypedTerm cData30928 cData5 :=
  (.bound (.succ .zero))

def cData30934 : TypedTerm cData30928 cData4 :=
  (.fst cData30933)

def cData30935 : TypedTerm cData30928 cData5 :=
  (.snd cData30929)

def cData30936 : TypedTerm cData30928 cData4 :=
  (.fst cData30935)

def cData30937 : TypedTerm cData30928 cData4 :=
  (.star cData30936)

def cData30938 : TypedTerm cData30928 cData4 :=
  (.mul cData30934 cData30937)

def cData30939 : TypedTerm cData30928 cData4 :=
  (.snd cData30933)

def cData30940 : TypedTerm cData30928 cData4 :=
  (.snd cData30935)

def cData30941 : TypedTerm cData30928 cData4 :=
  (.star cData30940)

def cData30942 : TypedTerm cData30928 cData4 :=
  (.mul cData30939 cData30941)

def cData30943 : TypedTerm cData30928 cData4 :=
  (.add cData30938 cData30942)

def cData30944 : TypedTerm cData30928 cData4 :=
  (.add cData30932 cData30943)

def cData30945 : TypedTerm cData30928 cData4 :=
  (.mul cData30944 cData30944)

def cData30946 : TypedTerm cData30928 cData4 :=
  (.mul cData30945 cData30944)

def cData30947 : TypedTerm cData30928 cData4 :=
  (.neg cData30943)

def cData30948 : TypedTerm cData30928 cData4 :=
  (.add cData30932 cData30947)

def cData30949 : TypedTerm cData30928 cData4 :=
  (.mul cData30948 cData30948)

def cData30950 : TypedTerm cData30928 cData4 :=
  (.mul cData30949 cData30948)

def cData30951 : TypedTerm cData30928 cData4 :=
  (.inv cData30950)

def cData30952 : TypedTerm cData30928 cData4 :=
  (.ite cData30931 cData30946 cData30951)

def cData30953 : TypedTerm cData30928 cData4 :=
  (.mul cData30930 cData30952)

def cData30954 : TypedTerm cData30926 cData4 :=
  (.sum cData30927 cData30953)

def cData30955 : TypedTerm cData30919 cData6 :=
  (.lam cData30954)

def cData30956 : TypedFormula cData30919 :=
  (.eq cData30925 cData30955)

def cData30957 : TypedTerm cData30919 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData30958 : TypedTerm cData30919 cData12 :=
  (.snd cData30957)

def cData30959 : TypedTerm cData30919 cData11 :=
  (.snd cData30958)

def cData30960 : TypedTerm cData30919 cData10 :=
  (.snd cData30959)

def cData30961 : TypedTerm cData30919 cData9 :=
  (.snd cData30960)

def cData30962 : TypedTerm cData30919 cData6 :=
  (.app cData30961 cData30924)

def cData30963 : TypedTerm cData30928 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData30964 : TypedTerm cData30928 cData11 :=
  (.snd cData30963)

def cData30965 : TypedTerm cData30928 cData10 :=
  (.snd cData30964)

def cData30966 : TypedTerm cData30928 cData5 :=
  (.fst cData30965)

def cData30967 : TypedTerm cData30928 cData4 :=
  (.fst cData30966)

def cData30968 : TypedTerm cData30928 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData30969 : TypedTerm cData30928 cData4 :=
  (.fst cData30968)

def cData30970 : TypedTerm cData30928 cData4 :=
  (.star cData30969)

def cData30971 : TypedTerm cData30928 cData4 :=
  (.mul cData30967 cData30970)

def cData30972 : TypedTerm cData30928 cData4 :=
  (.star cData30967)

def cData30973 : TypedTerm cData30928 cData4 :=
  (.mul cData30969 cData30972)

def cData30974 : TypedTerm cData30928 cData4 :=
  (.neg cData30973)

def cData30975 : TypedTerm cData30928 cData4 :=
  (.add cData30971 cData30974)

def cData30976 : TypedTerm cData30928 cData4 :=
  (.snd cData30966)

def cData30977 : TypedTerm cData30928 cData4 :=
  (.snd cData30968)

def cData30978 : TypedTerm cData30928 cData4 :=
  (.star cData30977)

def cData30979 : TypedTerm cData30928 cData4 :=
  (.mul cData30976 cData30978)

def cData30980 : TypedTerm cData30928 cData4 :=
  (.star cData30976)

def cData30981 : TypedTerm cData30928 cData4 :=
  (.mul cData30977 cData30980)

def cData30982 : TypedTerm cData30928 cData4 :=
  (.neg cData30981)

def cData30983 : TypedTerm cData30928 cData4 :=
  (.add cData30979 cData30982)

def cData30984 : TypedTerm cData30928 cData4 :=
  (.add cData30975 cData30983)

def cData30985 : TypedTerm cData30928 cData4 :=
  (.add cData30975 cData30984)

def cData30986 : TypedTerm cData30928 cData4 :=
  (.mul cData30985 cData30936)

def cData30987 : TypedTerm cData30928 cData4 :=
  (.mul cData30967 cData30978)

def cData30988 : TypedTerm cData30928 cData4 :=
  (.mul cData30969 cData30980)

def cData30989 : TypedTerm cData30928 cData4 :=
  (.neg cData30988)

def cData30990 : TypedTerm cData30928 cData4 :=
  (.add cData30987 cData30989)

def cData30991 : TypedTerm cData30928 cData4 :=
  (.mul cData30990 cData30940)

def cData30992 : TypedTerm cData30928 cData4 :=
  (.add cData30986 cData30991)

def cData30993 : TypedTerm cData30928 cData4 :=
  (.mul cData30976 cData30970)

def cData30994 : TypedTerm cData30928 cData4 :=
  (.mul cData30977 cData30972)

def cData30995 : TypedTerm cData30928 cData4 :=
  (.neg cData30994)

def cData30996 : TypedTerm cData30928 cData4 :=
  (.add cData30993 cData30995)

def cData30997 : TypedTerm cData30928 cData4 :=
  (.mul cData30996 cData30936)

def cData30998 : TypedTerm cData30928 cData4 :=
  (.add cData30983 cData30984)

def cData30999 : TypedTerm cData30928 cData4 :=
  (.mul cData30998 cData30940)

def cData31000 : TypedTerm cData30928 cData4 :=
  (.add cData30997 cData30999)

def cData31001 : TypedTerm cData30928 cData5 :=
  (.pair cData30992 cData31000)

def cData31002 : TypedTerm cData30928 cData4 :=
  (.fst cData31001)

def cData31003 : TypedTerm cData30928 cData4 :=
  (.star cData31002)

def cData31004 : TypedTerm cData30928 cData4 :=
  (.mul cData30934 cData31003)

def cData31005 : TypedTerm cData30928 cData4 :=
  (.snd cData31001)

def cData31006 : TypedTerm cData30928 cData4 :=
  (.star cData31005)

def cData31007 : TypedTerm cData30928 cData4 :=
  (.mul cData30939 cData31006)

def cData31008 : TypedTerm cData30928 cData4 :=
  (.add cData31004 cData31007)

def cData31009 : TypedTerm cData30928 cData4 :=
  (.add cData30932 cData31008)

def cData31010 : TypedTerm cData30928 cData4 :=
  (.mul cData31009 cData31009)

def cData31011 : TypedTerm cData30928 cData4 :=
  (.mul cData31010 cData31009)

def cData31012 : TypedTerm cData30928 cData4 :=
  (.neg cData31008)

def cData31013 : TypedTerm cData30928 cData4 :=
  (.add cData30932 cData31012)

def cData31014 : TypedTerm cData30928 cData4 :=
  (.mul cData31013 cData31013)

def cData31015 : TypedTerm cData30928 cData4 :=
  (.mul cData31014 cData31013)

def cData31016 : TypedTerm cData30928 cData4 :=
  (.inv cData31015)

def cData31017 : TypedTerm cData30928 cData4 :=
  (.ite cData30931 cData31011 cData31016)

def cData31018 : TypedTerm cData30928 cData4 :=
  (.mul cData30930 cData31017)

def cData31019 : TypedTerm cData30926 cData4 :=
  (.sum cData30927 cData31018)

def cData31020 : TypedTerm cData30919 cData6 :=
  (.lam cData31019)

def cData31021 : TypedFormula cData30919 :=
  (.eq cData30962 cData31020)

def cData31022 : TypedFormula cData30919 :=
  (.imp cData30956 cData31021)

def cData31023 : TypedFormula cData30918 :=
  (.all cData16 cData31022)

def cData31024 : TypedFormula cData28799 :=
  (.all cData8 cData31023)

def cData31025 : TypedFormula cData28799 :=
  (.conj cData30917 cData31024)

def cData31026 : TypedFormula cData28799 :=
  (.conj cData30886 cData31025)

def cData31027 : TypedFormula cData28799 :=
  (.conj cData30883 cData31026)

def cData31028 : TypedFormula cData28799 :=
  (.conj cData30880 cData31027)

def cData31029 : TypedFormula cData28799 :=
  (.conj cData30819 cData31028)

def cData31030 : TypedFormula cData28798 :=
  (.ex cData5 cData31029)

def cData31031 : TypedFormula cData28798 :=
  (.conj cData30796 cData31030)

def cData31032 : TypedFormula cData28798 :=
  (.conj cData30772 cData31031)

def cData31033 : TypedTerm cData28798 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData31034 : TypedTerm cData28798 cData4 :=
  (.fst cData31033)

def cData31035 : TypedTerm cData28798 cData4 :=
  (.mul cData30788 cData31034)

def cData31036 : TypedTerm cData28798 cData4 :=
  (.snd cData31033)

def cData31037 : TypedTerm cData28798 cData4 :=
  (.mul cData30791 cData31036)

def cData31038 : TypedTerm cData28798 cData4 :=
  (.add cData31035 cData31037)

def cData31039 : TypedFormula cData28798 :=
  (.eq cData31038 cData30672)

def cData31040 : TypedTerm cData28798 cData4 :=
  (.mul cData30787 cData31036)

def cData31041 : TypedTerm cData28798 cData4 :=
  (.mul cData30790 cData31034)

def cData31042 : TypedTerm cData28798 cData4 :=
  (.neg cData31041)

def cData31043 : TypedTerm cData28798 cData4 :=
  (.add cData31040 cData31042)

def cData31044 : TypedFormula cData28798 :=
  (.eq cData31043 cData30781)

def cData31045 : TypedFormula cData28798 :=
  (.conj cData31039 cData31044)

def cData31046 : TypedTerm cData28799 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData31047 : TypedFormula cData28799 :=
  (.eq cData30803 cData31046)

def cData31048 : TypedFormula cData28799 :=
  (.imp cData30819 cData31047)

def cData31049 : TypedFormula cData28798 :=
  (.all cData5 cData31048)

def cData31050 : TypedFormula cData28798 :=
  (.conj cData31045 cData31049)

def cData31051 : TypedTerm cData30719 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31052 : TypedTerm cData30719 cData11 :=
  (.snd cData31051)

def cData31053 : TypedTerm cData30719 cData10 :=
  (.snd cData31052)

def cData31054 : TypedTerm cData30719 cData9 :=
  (.snd cData31053)

def cData31055 : TypedTerm cData30719 cData6 :=
  (.app cData31054 cData30724)

def cData31056 : TypedFormula cData30719 :=
  (.eq cData31055 cData30769)

def cData31057 : TypedFormula cData30718 :=
  (.ex cData16 cData31056)

def cData31058 : TypedFormula cData28798 :=
  (.all cData8 cData31057)

def cData31059 : TypedFormula cData28798 :=
  (.conj cData31058 cData30796)

def cData31060 : List (TypedFormula cData28798) :=
  [cData30660, cData30680, cData30717, cData30758, cData31032, cData31050, cData31059]

def cData31061 : TypedTerm cData28799 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData31062 : TypedTerm cData28799 cData11 :=
  (.snd cData31061)

def cData31063 : TypedTerm cData28799 cData10 :=
  (.snd cData31062)

def cData31064 : TypedTerm cData28799 cData9 :=
  (.snd cData31063)

def cData31065 : TypedTerm cData28799 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData31066 : TypedTerm cData28799 cData6 :=
  (.app cData31064 cData31065)

def cData31067 : TypedTerm cData30682 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData31068 : List Ty :=
  [cData15, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31069 : TypedTerm cData31068 cData15 :=
  (.bound .zero)

def cData31070 : TypedTerm cData31068 cData4 :=
  (.fst cData31069)

def cData31071 : TypedTerm cData31068 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData31072 : TypedTerm cData31068 cData4 :=
  .one

def cData31073 : TypedTerm cData31068 cData5 :=
  (.bound (.succ .zero))

def cData31074 : TypedTerm cData31068 cData4 :=
  (.fst cData31073)

def cData31075 : TypedTerm cData31068 cData5 :=
  (.snd cData31069)

def cData31076 : TypedTerm cData31068 cData4 :=
  (.fst cData31075)

def cData31077 : TypedTerm cData31068 cData4 :=
  (.star cData31076)

def cData31078 : TypedTerm cData31068 cData4 :=
  (.mul cData31074 cData31077)

def cData31079 : TypedTerm cData31068 cData4 :=
  (.snd cData31073)

def cData31080 : TypedTerm cData31068 cData4 :=
  (.snd cData31075)

def cData31081 : TypedTerm cData31068 cData4 :=
  (.star cData31080)

def cData31082 : TypedTerm cData31068 cData4 :=
  (.mul cData31079 cData31081)

def cData31083 : TypedTerm cData31068 cData4 :=
  (.add cData31078 cData31082)

def cData31084 : TypedTerm cData31068 cData4 :=
  (.add cData31072 cData31083)

def cData31085 : TypedTerm cData31068 cData4 :=
  (.mul cData31084 cData31084)

def cData31086 : TypedTerm cData31068 cData4 :=
  (.mul cData31085 cData31084)

def cData31087 : TypedTerm cData31068 cData4 :=
  (.neg cData31083)

def cData31088 : TypedTerm cData31068 cData4 :=
  (.add cData31072 cData31087)

def cData31089 : TypedTerm cData31068 cData4 :=
  (.mul cData31088 cData31088)

def cData31090 : TypedTerm cData31068 cData4 :=
  (.mul cData31089 cData31088)

def cData31091 : TypedTerm cData31068 cData4 :=
  (.inv cData31090)

def cData31092 : TypedTerm cData31068 cData4 :=
  (.ite cData31071 cData31086 cData31091)

def cData31093 : TypedTerm cData31068 cData4 :=
  (.mul cData31070 cData31092)

def cData31094 : TypedTerm cData30682 cData4 :=
  (.sum cData31067 cData31093)

def cData31095 : TypedTerm cData28799 cData6 :=
  (.lam cData31094)

def cData31096 : TypedFormula cData28799 :=
  (.eq cData31066 cData31095)

def cData31097 : TypedTerm cData28799 cData5 :=
  (.fst cData31063)

def cData31098 : TypedTerm cData28799 cData4 :=
  (.fst cData31097)

def cData31099 : TypedTerm cData28799 cData4 :=
  (.star cData31098)

def cData31100 : TypedTerm cData28799 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData31101 : TypedTerm cData28799 cData4 :=
  (.fst cData31100)

def cData31102 : TypedTerm cData28799 cData4 :=
  (.mul cData31099 cData31101)

def cData31103 : TypedTerm cData28799 cData4 :=
  (.snd cData31097)

def cData31104 : TypedTerm cData28799 cData4 :=
  (.star cData31103)

def cData31105 : TypedTerm cData28799 cData4 :=
  (.snd cData31100)

def cData31106 : TypedTerm cData28799 cData4 :=
  (.mul cData31104 cData31105)

def cData31107 : TypedTerm cData28799 cData4 :=
  (.add cData31102 cData31106)

def cData31108 : TypedFormula cData28799 :=
  (.eq cData31107 cData30811)

def cData31109 : TypedTerm cData28799 cData4 :=
  (.mul cData31098 cData31105)

def cData31110 : TypedTerm cData28799 cData4 :=
  (.mul cData31103 cData31101)

def cData31111 : TypedTerm cData28799 cData4 :=
  (.neg cData31110)

def cData31112 : TypedTerm cData28799 cData4 :=
  (.add cData31109 cData31111)

def cData31113 : TypedTerm cData28799 cData4 :=
  (.fst cData31062)

def cData31114 : TypedFormula cData28799 :=
  (.eq cData31112 cData31113)

def cData31115 : TypedFormula cData28799 :=
  (.conj cData31108 cData31114)

def cData31116 : TypedTerm cData28799 cData7 :=
  (.fst cData31061)

def cData31117 : TypedTerm cData30822 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData31118 : TypedTerm cData30822 cData4 :=
  .one

def cData31119 : TypedTerm cData30822 cData4 :=
  (.star cData30868)

def cData31120 : TypedTerm cData30822 cData4 :=
  (.mul cData30848 cData31119)

def cData31121 : TypedTerm cData30822 cData4 :=
  (.star cData30870)

def cData31122 : TypedTerm cData30822 cData4 :=
  (.mul cData30854 cData31121)

def cData31123 : TypedTerm cData30822 cData4 :=
  (.add cData31120 cData31122)

def cData31124 : TypedTerm cData30822 cData4 :=
  (.add cData31118 cData31123)

def cData31125 : TypedTerm cData30822 cData4 :=
  (.mul cData31124 cData31124)

def cData31126 : TypedTerm cData30822 cData4 :=
  (.mul cData31125 cData31124)

def cData31127 : TypedTerm cData30822 cData4 :=
  (.neg cData31123)

def cData31128 : TypedTerm cData30822 cData4 :=
  (.add cData31118 cData31127)

def cData31129 : TypedTerm cData30822 cData4 :=
  (.mul cData31128 cData31128)

def cData31130 : TypedTerm cData30822 cData4 :=
  (.mul cData31129 cData31128)

def cData31131 : TypedTerm cData30822 cData4 :=
  (.inv cData31130)

def cData31132 : TypedTerm cData30822 cData4 :=
  (.ite cData31117 cData31126 cData31131)

def cData31133 : TypedTerm cData30682 cData6 :=
  (.lam cData31132)

def cData31134 : TypedTerm cData28799 cData7 :=
  (.lam cData31133)

def cData31135 : TypedFormula cData28799 :=
  (.eq cData31116 cData31134)

def cData31136 : TypedTerm cData28799 cData4 :=
  (.star cData31113)

def cData31137 : TypedTerm cData28799 cData4 :=
  (.mul cData31136 cData31113)

def cData31138 : TypedTerm cData28799 cData4 :=
  .one

def cData31139 : TypedFormula cData28799 :=
  (.eq cData31137 cData31138)

def cData31140 : TypedTerm cData28799 cData4 :=
  (.mul cData31099 cData31098)

def cData31141 : TypedTerm cData28799 cData4 :=
  (.mul cData31104 cData31103)

def cData31142 : TypedTerm cData28799 cData4 :=
  (.add cData31140 cData31141)

def cData31143 : TypedFormula cData28799 :=
  (.eq cData31142 cData31138)

def cData31144 : TypedFormula cData28799 :=
  (.conj cData31139 cData31143)

def cData31145 : TypedFormula cData28799 :=
  (.conj cData31135 cData31144)

def cData31146 : TypedTerm cData30919 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData31147 : TypedTerm cData30919 cData11 :=
  (.snd cData31146)

def cData31148 : TypedTerm cData30919 cData10 :=
  (.snd cData31147)

def cData31149 : TypedTerm cData30919 cData9 :=
  (.snd cData31148)

def cData31150 : TypedTerm cData30919 cData6 :=
  (.app cData31149 cData30924)

def cData31151 : TypedTerm cData30928 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31152 : TypedTerm cData30928 cData4 :=
  (.ite cData31151 cData30946 cData30951)

def cData31153 : TypedTerm cData30928 cData4 :=
  (.mul cData30930 cData31152)

def cData31154 : TypedTerm cData30926 cData4 :=
  (.sum cData30927 cData31153)

def cData31155 : TypedTerm cData30919 cData6 :=
  (.lam cData31154)

def cData31156 : TypedFormula cData30919 :=
  (.eq cData31150 cData31155)

def cData31157 : TypedFormula cData30918 :=
  (.ex cData16 cData31156)

def cData31158 : TypedFormula cData28799 :=
  (.all cData8 cData31157)

def cData31159 : TypedFormula cData30919 :=
  (.eq cData30962 cData30955)

def cData31160 : TypedFormula cData30918 :=
  (.ex cData16 cData31159)

def cData31161 : TypedFormula cData28799 :=
  (.all cData8 cData31160)

def cData31162 : TypedTerm cData28799 cData7 :=
  (.fst cData30797)

def cData31163 : TypedTerm cData30822 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData31164 : TypedTerm cData30822 cData4 :=
  (.ite cData31163 cData31126 cData31131)

def cData31165 : TypedTerm cData30682 cData6 :=
  (.lam cData31164)

def cData31166 : TypedTerm cData28799 cData7 :=
  (.lam cData31165)

def cData31167 : TypedFormula cData28799 :=
  (.eq cData31162 cData31166)

def cData31168 : TypedTerm cData28799 cData4 :=
  (.star cData30817)

def cData31169 : TypedTerm cData28799 cData4 :=
  (.mul cData31168 cData30817)

def cData31170 : TypedFormula cData28799 :=
  (.eq cData31169 cData31138)

def cData31171 : TypedTerm cData28799 cData4 :=
  (.mul cData30802 cData30801)

def cData31172 : TypedTerm cData28799 cData4 :=
  (.mul cData30807 cData30806)

def cData31173 : TypedTerm cData28799 cData4 :=
  (.add cData31171 cData31172)

def cData31174 : TypedFormula cData28799 :=
  (.eq cData31173 cData31138)

def cData31175 : TypedFormula cData28799 :=
  (.conj cData31170 cData31174)

def cData31176 : TypedFormula cData28799 :=
  (.conj cData31167 cData31175)

def cData31177 : TypedTerm cData30682 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31178 : TypedTerm cData30682 cData11 :=
  (.snd cData31177)

def cData31179 : TypedTerm cData30682 cData10 :=
  (.snd cData31178)

def cData31180 : TypedTerm cData30682 cData5 :=
  (.fst cData31179)

def cData31181 : TypedTerm cData30682 cData4 :=
  (.fst cData31180)

def cData31182 : TypedTerm cData30682 cData4 :=
  (.star cData31181)

def cData31183 : TypedTerm cData30682 cData4 :=
  (.mul cData31182 cData30688)

def cData31184 : TypedTerm cData30682 cData4 :=
  (.snd cData31180)

def cData31185 : TypedTerm cData30682 cData4 :=
  (.star cData31184)

def cData31186 : TypedTerm cData30682 cData4 :=
  (.mul cData31185 cData30692)

def cData31187 : TypedTerm cData30682 cData4 :=
  (.add cData31183 cData31186)

def cData31188 : TypedTerm cData30682 cData4 :=
  .zero

def cData31189 : TypedFormula cData30682 :=
  (.eq cData31187 cData31188)

def cData31190 : TypedTerm cData30682 cData4 :=
  (.mul cData31181 cData30692)

def cData31191 : TypedTerm cData30682 cData4 :=
  (.mul cData31184 cData30688)

def cData31192 : TypedTerm cData30682 cData4 :=
  (.neg cData31191)

def cData31193 : TypedTerm cData30682 cData4 :=
  (.add cData31190 cData31192)

def cData31194 : TypedTerm cData30682 cData4 :=
  (.fst cData31178)

def cData31195 : TypedFormula cData30682 :=
  (.eq cData31193 cData31194)

def cData31196 : TypedFormula cData30682 :=
  (.conj cData31189 cData31195)

def cData31197 : TypedTerm cData30682 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData31198 : TypedTerm cData30682 cData7 :=
  (.fst cData31197)

def cData31199 : List Ty :=
  [cData5, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31200 : TypedTerm cData31199 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData31201 : TypedTerm cData31199 cData7 :=
  (.fst cData31200)

def cData31202 : TypedTerm cData31199 cData11 :=
  (.snd cData31200)

def cData31203 : TypedTerm cData31199 cData10 :=
  (.snd cData31202)

def cData31204 : TypedTerm cData31199 cData5 :=
  (.fst cData31203)

def cData31205 : TypedTerm cData31199 cData4 :=
  (.fst cData31204)

def cData31206 : TypedTerm cData31199 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData31207 : TypedTerm cData31199 cData4 :=
  (.fst cData31206)

def cData31208 : TypedTerm cData31199 cData4 :=
  (.star cData31207)

def cData31209 : TypedTerm cData31199 cData4 :=
  (.mul cData31205 cData31208)

def cData31210 : TypedTerm cData31199 cData4 :=
  (.star cData31205)

def cData31211 : TypedTerm cData31199 cData4 :=
  (.mul cData31207 cData31210)

def cData31212 : TypedTerm cData31199 cData4 :=
  (.neg cData31211)

def cData31213 : TypedTerm cData31199 cData4 :=
  (.add cData31209 cData31212)

def cData31214 : TypedTerm cData31199 cData4 :=
  (.snd cData31204)

def cData31215 : TypedTerm cData31199 cData4 :=
  (.snd cData31206)

def cData31216 : TypedTerm cData31199 cData4 :=
  (.star cData31215)

def cData31217 : TypedTerm cData31199 cData4 :=
  (.mul cData31214 cData31216)

def cData31218 : TypedTerm cData31199 cData4 :=
  (.star cData31214)

def cData31219 : TypedTerm cData31199 cData4 :=
  (.mul cData31215 cData31218)

def cData31220 : TypedTerm cData31199 cData4 :=
  (.neg cData31219)

def cData31221 : TypedTerm cData31199 cData4 :=
  (.add cData31217 cData31220)

def cData31222 : TypedTerm cData31199 cData4 :=
  (.add cData31213 cData31221)

def cData31223 : TypedTerm cData31199 cData4 :=
  (.add cData31213 cData31222)

def cData31224 : TypedTerm cData31199 cData5 :=
  (.bound (.succ .zero))

def cData31225 : TypedTerm cData31199 cData4 :=
  (.fst cData31224)

def cData31226 : TypedTerm cData31199 cData4 :=
  (.mul cData31223 cData31225)

def cData31227 : TypedTerm cData31199 cData4 :=
  (.mul cData31205 cData31216)

def cData31228 : TypedTerm cData31199 cData4 :=
  (.mul cData31207 cData31218)

def cData31229 : TypedTerm cData31199 cData4 :=
  (.neg cData31228)

def cData31230 : TypedTerm cData31199 cData4 :=
  (.add cData31227 cData31229)

def cData31231 : TypedTerm cData31199 cData4 :=
  (.snd cData31224)

def cData31232 : TypedTerm cData31199 cData4 :=
  (.mul cData31230 cData31231)

def cData31233 : TypedTerm cData31199 cData4 :=
  (.add cData31226 cData31232)

def cData31234 : TypedTerm cData31199 cData4 :=
  (.mul cData31214 cData31208)

def cData31235 : TypedTerm cData31199 cData4 :=
  (.mul cData31215 cData31210)

def cData31236 : TypedTerm cData31199 cData4 :=
  (.neg cData31235)

def cData31237 : TypedTerm cData31199 cData4 :=
  (.add cData31234 cData31236)

def cData31238 : TypedTerm cData31199 cData4 :=
  (.mul cData31237 cData31225)

def cData31239 : TypedTerm cData31199 cData4 :=
  (.add cData31221 cData31222)

def cData31240 : TypedTerm cData31199 cData4 :=
  (.mul cData31239 cData31231)

def cData31241 : TypedTerm cData31199 cData4 :=
  (.add cData31238 cData31240)

def cData31242 : TypedTerm cData31199 cData5 :=
  (.pair cData31233 cData31241)

def cData31243 : TypedTerm cData31199 cData6 :=
  (.app cData31201 cData31242)

def cData31244 : TypedTerm cData31199 cData5 :=
  (.bound .zero)

def cData31245 : TypedTerm cData31199 cData4 :=
  (.fst cData31244)

def cData31246 : TypedTerm cData31199 cData4 :=
  (.mul cData31223 cData31245)

def cData31247 : TypedTerm cData31199 cData4 :=
  (.snd cData31244)

def cData31248 : TypedTerm cData31199 cData4 :=
  (.mul cData31230 cData31247)

def cData31249 : TypedTerm cData31199 cData4 :=
  (.add cData31246 cData31248)

def cData31250 : TypedTerm cData31199 cData4 :=
  (.mul cData31237 cData31245)

def cData31251 : TypedTerm cData31199 cData4 :=
  (.mul cData31239 cData31247)

def cData31252 : TypedTerm cData31199 cData4 :=
  (.add cData31250 cData31251)

def cData31253 : TypedTerm cData31199 cData5 :=
  (.pair cData31249 cData31252)

def cData31254 : TypedTerm cData31199 cData4 :=
  (.app cData31243 cData31253)

def cData31255 : TypedTerm cData30822 cData6 :=
  (.lam cData31254)

def cData31256 : TypedTerm cData30682 cData7 :=
  (.lam cData31255)

def cData31257 : TypedFormula cData30682 :=
  (.eq cData31198 cData31256)

def cData31258 : TypedTerm cData30682 cData12 :=
  (.snd cData31197)

def cData31259 : TypedTerm cData30682 cData7 :=
  (.fst cData31258)

def cData31260 : TypedFormula cData30682 :=
  (.eq cData31259 cData31198)

def cData31261 : TypedTerm cData30682 cData11 :=
  (.snd cData31258)

def cData31262 : TypedTerm cData30682 cData4 :=
  (.fst cData31261)

def cData31263 : TypedFormula cData30682 :=
  (.eq cData31262 cData31194)

def cData31264 : TypedTerm cData30682 cData10 :=
  (.snd cData31261)

def cData31265 : TypedTerm cData30682 cData5 :=
  (.fst cData31264)

def cData31266 : TypedTerm cData30682 cData4 :=
  (.mul cData31181 cData30689)

def cData31267 : TypedTerm cData30682 cData4 :=
  (.mul cData30688 cData31182)

def cData31268 : TypedTerm cData30682 cData4 :=
  (.neg cData31267)

def cData31269 : TypedTerm cData30682 cData4 :=
  (.add cData31266 cData31268)

def cData31270 : TypedTerm cData30682 cData4 :=
  (.mul cData31184 cData30693)

def cData31271 : TypedTerm cData30682 cData4 :=
  (.mul cData30692 cData31185)

def cData31272 : TypedTerm cData30682 cData4 :=
  (.neg cData31271)

def cData31273 : TypedTerm cData30682 cData4 :=
  (.add cData31270 cData31272)

def cData31274 : TypedTerm cData30682 cData4 :=
  (.add cData31269 cData31273)

def cData31275 : TypedTerm cData30682 cData4 :=
  (.add cData31269 cData31274)

def cData31276 : TypedTerm cData30682 cData4 :=
  (.mul cData31275 cData31181)

def cData31277 : TypedTerm cData30682 cData4 :=
  (.mul cData31181 cData30693)

def cData31278 : TypedTerm cData30682 cData4 :=
  (.mul cData30688 cData31185)

def cData31279 : TypedTerm cData30682 cData4 :=
  (.neg cData31278)

def cData31280 : TypedTerm cData30682 cData4 :=
  (.add cData31277 cData31279)

def cData31281 : TypedTerm cData30682 cData4 :=
  (.mul cData31280 cData31184)

def cData31282 : TypedTerm cData30682 cData4 :=
  (.add cData31276 cData31281)

def cData31283 : TypedTerm cData30682 cData4 :=
  (.mul cData31184 cData30689)

def cData31284 : TypedTerm cData30682 cData4 :=
  (.mul cData30692 cData31182)

def cData31285 : TypedTerm cData30682 cData4 :=
  (.neg cData31284)

def cData31286 : TypedTerm cData30682 cData4 :=
  (.add cData31283 cData31285)

def cData31287 : TypedTerm cData30682 cData4 :=
  (.mul cData31286 cData31181)

def cData31288 : TypedTerm cData30682 cData4 :=
  (.add cData31273 cData31274)

def cData31289 : TypedTerm cData30682 cData4 :=
  (.mul cData31288 cData31184)

def cData31290 : TypedTerm cData30682 cData4 :=
  (.add cData31287 cData31289)

def cData31291 : TypedTerm cData30682 cData5 :=
  (.pair cData31282 cData31290)

def cData31292 : TypedFormula cData30682 :=
  (.eq cData31265 cData31291)

def cData31293 : List Ty :=
  [cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31294 : List Ty :=
  [cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31295 : TypedTerm cData31294 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData31296 : TypedTerm cData31294 cData11 :=
  (.snd cData31295)

def cData31297 : TypedTerm cData31294 cData10 :=
  (.snd cData31296)

def cData31298 : TypedTerm cData31294 cData9 :=
  (.snd cData31297)

def cData31299 : TypedTerm cData31294 cData8 :=
  (.bound (.succ .zero))

def cData31300 : TypedTerm cData31294 cData6 :=
  (.app cData31298 cData31299)

def cData31301 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31302 : TypedTerm cData31301 cData16 :=
  (.bound (.succ .zero))

def cData31303 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31304 : TypedTerm cData31303 cData15 :=
  (.bound .zero)

def cData31305 : TypedTerm cData31303 cData4 :=
  (.fst cData31304)

def cData31306 : TypedTerm cData31303 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData31307 : TypedTerm cData31303 cData4 :=
  .one

def cData31308 : TypedTerm cData31303 cData5 :=
  (.bound (.succ .zero))

def cData31309 : TypedTerm cData31303 cData4 :=
  (.fst cData31308)

def cData31310 : TypedTerm cData31303 cData5 :=
  (.snd cData31304)

def cData31311 : TypedTerm cData31303 cData4 :=
  (.fst cData31310)

def cData31312 : TypedTerm cData31303 cData4 :=
  (.star cData31311)

def cData31313 : TypedTerm cData31303 cData4 :=
  (.mul cData31309 cData31312)

def cData31314 : TypedTerm cData31303 cData4 :=
  (.snd cData31308)

def cData31315 : TypedTerm cData31303 cData4 :=
  (.snd cData31310)

def cData31316 : TypedTerm cData31303 cData4 :=
  (.star cData31315)

def cData31317 : TypedTerm cData31303 cData4 :=
  (.mul cData31314 cData31316)

def cData31318 : TypedTerm cData31303 cData4 :=
  (.add cData31313 cData31317)

def cData31319 : TypedTerm cData31303 cData4 :=
  (.add cData31307 cData31318)

def cData31320 : TypedTerm cData31303 cData4 :=
  (.mul cData31319 cData31319)

def cData31321 : TypedTerm cData31303 cData4 :=
  (.mul cData31320 cData31319)

def cData31322 : TypedTerm cData31303 cData4 :=
  (.neg cData31318)

def cData31323 : TypedTerm cData31303 cData4 :=
  (.add cData31307 cData31322)

def cData31324 : TypedTerm cData31303 cData4 :=
  (.mul cData31323 cData31323)

def cData31325 : TypedTerm cData31303 cData4 :=
  (.mul cData31324 cData31323)

def cData31326 : TypedTerm cData31303 cData4 :=
  (.inv cData31325)

def cData31327 : TypedTerm cData31303 cData4 :=
  (.ite cData31306 cData31321 cData31326)

def cData31328 : TypedTerm cData31303 cData4 :=
  (.mul cData31305 cData31327)

def cData31329 : TypedTerm cData31301 cData4 :=
  (.sum cData31302 cData31328)

def cData31330 : TypedTerm cData31294 cData6 :=
  (.lam cData31329)

def cData31331 : TypedFormula cData31294 :=
  (.eq cData31300 cData31330)

def cData31332 : TypedTerm cData31294 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31333 : TypedTerm cData31294 cData12 :=
  (.snd cData31332)

def cData31334 : TypedTerm cData31294 cData11 :=
  (.snd cData31333)

def cData31335 : TypedTerm cData31294 cData10 :=
  (.snd cData31334)

def cData31336 : TypedTerm cData31294 cData9 :=
  (.snd cData31335)

def cData31337 : TypedTerm cData31294 cData6 :=
  (.app cData31336 cData31299)

def cData31338 : TypedTerm cData31303 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData31339 : TypedTerm cData31303 cData11 :=
  (.snd cData31338)

def cData31340 : TypedTerm cData31303 cData10 :=
  (.snd cData31339)

def cData31341 : TypedTerm cData31303 cData5 :=
  (.fst cData31340)

def cData31342 : TypedTerm cData31303 cData4 :=
  (.fst cData31341)

def cData31343 : TypedTerm cData31303 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData31344 : TypedTerm cData31303 cData4 :=
  (.fst cData31343)

def cData31345 : TypedTerm cData31303 cData4 :=
  (.star cData31344)

def cData31346 : TypedTerm cData31303 cData4 :=
  (.mul cData31342 cData31345)

def cData31347 : TypedTerm cData31303 cData4 :=
  (.star cData31342)

def cData31348 : TypedTerm cData31303 cData4 :=
  (.mul cData31344 cData31347)

def cData31349 : TypedTerm cData31303 cData4 :=
  (.neg cData31348)

def cData31350 : TypedTerm cData31303 cData4 :=
  (.add cData31346 cData31349)

def cData31351 : TypedTerm cData31303 cData4 :=
  (.snd cData31341)

def cData31352 : TypedTerm cData31303 cData4 :=
  (.snd cData31343)

def cData31353 : TypedTerm cData31303 cData4 :=
  (.star cData31352)

def cData31354 : TypedTerm cData31303 cData4 :=
  (.mul cData31351 cData31353)

def cData31355 : TypedTerm cData31303 cData4 :=
  (.star cData31351)

def cData31356 : TypedTerm cData31303 cData4 :=
  (.mul cData31352 cData31355)

def cData31357 : TypedTerm cData31303 cData4 :=
  (.neg cData31356)

def cData31358 : TypedTerm cData31303 cData4 :=
  (.add cData31354 cData31357)

def cData31359 : TypedTerm cData31303 cData4 :=
  (.add cData31350 cData31358)

def cData31360 : TypedTerm cData31303 cData4 :=
  (.add cData31350 cData31359)

def cData31361 : TypedTerm cData31303 cData4 :=
  (.mul cData31360 cData31311)

def cData31362 : TypedTerm cData31303 cData4 :=
  (.mul cData31342 cData31353)

def cData31363 : TypedTerm cData31303 cData4 :=
  (.mul cData31344 cData31355)

def cData31364 : TypedTerm cData31303 cData4 :=
  (.neg cData31363)

def cData31365 : TypedTerm cData31303 cData4 :=
  (.add cData31362 cData31364)

def cData31366 : TypedTerm cData31303 cData4 :=
  (.mul cData31365 cData31315)

def cData31367 : TypedTerm cData31303 cData4 :=
  (.add cData31361 cData31366)

def cData31368 : TypedTerm cData31303 cData4 :=
  (.mul cData31351 cData31345)

def cData31369 : TypedTerm cData31303 cData4 :=
  (.mul cData31352 cData31347)

def cData31370 : TypedTerm cData31303 cData4 :=
  (.neg cData31369)

def cData31371 : TypedTerm cData31303 cData4 :=
  (.add cData31368 cData31370)

def cData31372 : TypedTerm cData31303 cData4 :=
  (.mul cData31371 cData31311)

def cData31373 : TypedTerm cData31303 cData4 :=
  (.add cData31358 cData31359)

def cData31374 : TypedTerm cData31303 cData4 :=
  (.mul cData31373 cData31315)

def cData31375 : TypedTerm cData31303 cData4 :=
  (.add cData31372 cData31374)

def cData31376 : TypedTerm cData31303 cData5 :=
  (.pair cData31367 cData31375)

def cData31377 : TypedTerm cData31303 cData4 :=
  (.fst cData31376)

def cData31378 : TypedTerm cData31303 cData4 :=
  (.star cData31377)

def cData31379 : TypedTerm cData31303 cData4 :=
  (.mul cData31309 cData31378)

def cData31380 : TypedTerm cData31303 cData4 :=
  (.snd cData31376)

def cData31381 : TypedTerm cData31303 cData4 :=
  (.star cData31380)

def cData31382 : TypedTerm cData31303 cData4 :=
  (.mul cData31314 cData31381)

def cData31383 : TypedTerm cData31303 cData4 :=
  (.add cData31379 cData31382)

def cData31384 : TypedTerm cData31303 cData4 :=
  (.add cData31307 cData31383)

def cData31385 : TypedTerm cData31303 cData4 :=
  (.mul cData31384 cData31384)

def cData31386 : TypedTerm cData31303 cData4 :=
  (.mul cData31385 cData31384)

def cData31387 : TypedTerm cData31303 cData4 :=
  (.neg cData31383)

def cData31388 : TypedTerm cData31303 cData4 :=
  (.add cData31307 cData31387)

def cData31389 : TypedTerm cData31303 cData4 :=
  (.mul cData31388 cData31388)

def cData31390 : TypedTerm cData31303 cData4 :=
  (.mul cData31389 cData31388)

def cData31391 : TypedTerm cData31303 cData4 :=
  (.inv cData31390)

def cData31392 : TypedTerm cData31303 cData4 :=
  (.ite cData31306 cData31386 cData31391)

def cData31393 : TypedTerm cData31303 cData4 :=
  (.mul cData31305 cData31392)

def cData31394 : TypedTerm cData31301 cData4 :=
  (.sum cData31302 cData31393)

def cData31395 : TypedTerm cData31294 cData6 :=
  (.lam cData31394)

def cData31396 : TypedFormula cData31294 :=
  (.eq cData31337 cData31395)

def cData31397 : TypedFormula cData31294 :=
  (.imp cData31331 cData31396)

def cData31398 : TypedFormula cData31293 :=
  (.all cData16 cData31397)

def cData31399 : TypedFormula cData30682 :=
  (.all cData8 cData31398)

def cData31400 : TypedFormula cData30682 :=
  (.conj cData31292 cData31399)

def cData31401 : TypedFormula cData30682 :=
  (.conj cData31263 cData31400)

def cData31402 : TypedFormula cData30682 :=
  (.conj cData31260 cData31401)

def cData31403 : TypedFormula cData30682 :=
  (.conj cData31257 cData31402)

def cData31404 : TypedFormula cData30682 :=
  (.conj cData31196 cData31403)

def cData31405 : TypedFormula cData28799 :=
  (.ex cData5 cData31404)

def cData31406 : TypedFormula cData28799 :=
  (.conj cData31176 cData31405)

def cData31407 : TypedFormula cData28799 :=
  (.conj cData31161 cData31406)

def cData31408 : TypedTerm cData28799 cData4 :=
  (.fst cData31046)

def cData31409 : TypedTerm cData28799 cData4 :=
  (.mul cData30802 cData31408)

def cData31410 : TypedTerm cData28799 cData4 :=
  (.snd cData31046)

def cData31411 : TypedTerm cData28799 cData4 :=
  (.mul cData30807 cData31410)

def cData31412 : TypedTerm cData28799 cData4 :=
  (.add cData31409 cData31411)

def cData31413 : TypedFormula cData28799 :=
  (.eq cData31412 cData30811)

def cData31414 : TypedTerm cData28799 cData4 :=
  (.mul cData30801 cData31410)

def cData31415 : TypedTerm cData28799 cData4 :=
  (.mul cData30806 cData31408)

def cData31416 : TypedTerm cData28799 cData4 :=
  (.neg cData31415)

def cData31417 : TypedTerm cData28799 cData4 :=
  (.add cData31414 cData31416)

def cData31418 : TypedFormula cData28799 :=
  (.eq cData31417 cData30817)

def cData31419 : TypedFormula cData28799 :=
  (.conj cData31413 cData31418)

def cData31420 : TypedTerm cData30682 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData31421 : TypedFormula cData30682 :=
  (.eq cData30687 cData31420)

def cData31422 : TypedFormula cData30682 :=
  (.imp cData31196 cData31421)

def cData31423 : TypedFormula cData28799 :=
  (.all cData5 cData31422)

def cData31424 : TypedFormula cData28799 :=
  (.conj cData31419 cData31423)

def cData31425 : TypedFormula cData30918 :=
  (.ex cData16 cData30956)

def cData31426 : TypedFormula cData28799 :=
  (.all cData8 cData31425)

def cData31427 : TypedFormula cData28799 :=
  (.conj cData31426 cData31176)

def cData31428 : List (TypedFormula cData28799) :=
  [cData31096, cData31115, cData31145, cData31158, cData31407, cData31424, cData31427]

def cData31429 : TypedTerm cData28800 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData31430 : TypedTerm cData28800 cData11 :=
  (.snd cData31429)

def cData31431 : TypedTerm cData28800 cData10 :=
  (.snd cData31430)

def cData31432 : TypedTerm cData28800 cData9 :=
  (.snd cData31431)

def cData31433 : TypedTerm cData28800 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData31434 : TypedTerm cData28800 cData6 :=
  (.app cData31432 cData31433)

def cData31435 : List Ty :=
  [cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31436 : TypedTerm cData31435 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData31437 : List Ty :=
  [cData15, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31438 : TypedTerm cData31437 cData15 :=
  (.bound .zero)

def cData31439 : TypedTerm cData31437 cData4 :=
  (.fst cData31438)

def cData31440 : TypedTerm cData31437 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData31441 : TypedTerm cData31437 cData4 :=
  .one

def cData31442 : TypedTerm cData31437 cData5 :=
  (.bound (.succ .zero))

def cData31443 : TypedTerm cData31437 cData4 :=
  (.fst cData31442)

def cData31444 : TypedTerm cData31437 cData5 :=
  (.snd cData31438)

def cData31445 : TypedTerm cData31437 cData4 :=
  (.fst cData31444)

def cData31446 : TypedTerm cData31437 cData4 :=
  (.star cData31445)

def cData31447 : TypedTerm cData31437 cData4 :=
  (.mul cData31443 cData31446)

def cData31448 : TypedTerm cData31437 cData4 :=
  (.snd cData31442)

def cData31449 : TypedTerm cData31437 cData4 :=
  (.snd cData31444)

def cData31450 : TypedTerm cData31437 cData4 :=
  (.star cData31449)

def cData31451 : TypedTerm cData31437 cData4 :=
  (.mul cData31448 cData31450)

def cData31452 : TypedTerm cData31437 cData4 :=
  (.add cData31447 cData31451)

def cData31453 : TypedTerm cData31437 cData4 :=
  (.add cData31441 cData31452)

def cData31454 : TypedTerm cData31437 cData4 :=
  (.mul cData31453 cData31453)

def cData31455 : TypedTerm cData31437 cData4 :=
  (.mul cData31454 cData31453)

def cData31456 : TypedTerm cData31437 cData4 :=
  (.neg cData31452)

def cData31457 : TypedTerm cData31437 cData4 :=
  (.add cData31441 cData31456)

def cData31458 : TypedTerm cData31437 cData4 :=
  (.mul cData31457 cData31457)

def cData31459 : TypedTerm cData31437 cData4 :=
  (.mul cData31458 cData31457)

def cData31460 : TypedTerm cData31437 cData4 :=
  (.inv cData31459)

def cData31461 : TypedTerm cData31437 cData4 :=
  (.ite cData31440 cData31455 cData31460)

def cData31462 : TypedTerm cData31437 cData4 :=
  (.mul cData31439 cData31461)

def cData31463 : TypedTerm cData31435 cData4 :=
  (.sum cData31436 cData31462)

def cData31464 : TypedTerm cData28800 cData6 :=
  (.lam cData31463)

def cData31465 : TypedFormula cData28800 :=
  (.eq cData31434 cData31464)

def cData31466 : TypedTerm cData28800 cData5 :=
  (.fst cData31431)

def cData31467 : TypedTerm cData28800 cData4 :=
  (.fst cData31466)

def cData31468 : TypedTerm cData28800 cData4 :=
  (.star cData31467)

def cData31469 : TypedTerm cData28800 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData31470 : TypedTerm cData28800 cData4 :=
  (.fst cData31469)

def cData31471 : TypedTerm cData28800 cData4 :=
  (.mul cData31468 cData31470)

def cData31472 : TypedTerm cData28800 cData4 :=
  (.snd cData31466)

def cData31473 : TypedTerm cData28800 cData4 :=
  (.star cData31472)

def cData31474 : TypedTerm cData28800 cData4 :=
  (.snd cData31469)

def cData31475 : TypedTerm cData28800 cData4 :=
  (.mul cData31473 cData31474)

def cData31476 : TypedTerm cData28800 cData4 :=
  (.add cData31471 cData31475)

def cData31477 : TypedTerm cData28800 cData4 :=
  .zero

def cData31478 : TypedFormula cData28800 :=
  (.eq cData31476 cData31477)

def cData31479 : TypedTerm cData28800 cData4 :=
  (.mul cData31467 cData31474)

def cData31480 : TypedTerm cData28800 cData4 :=
  (.mul cData31472 cData31470)

def cData31481 : TypedTerm cData28800 cData4 :=
  (.neg cData31480)

def cData31482 : TypedTerm cData28800 cData4 :=
  (.add cData31479 cData31481)

def cData31483 : TypedTerm cData28800 cData4 :=
  (.fst cData31430)

def cData31484 : TypedFormula cData28800 :=
  (.eq cData31482 cData31483)

def cData31485 : TypedFormula cData28800 :=
  (.conj cData31478 cData31484)

def cData31486 : TypedTerm cData28800 cData7 :=
  (.fst cData31429)

def cData31487 : List Ty :=
  [cData5, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31488 : TypedTerm cData31487 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData31489 : TypedTerm cData31487 cData4 :=
  .one

def cData31490 : TypedTerm cData31487 cData5 :=
  (.bound (.succ .zero))

def cData31491 : TypedTerm cData31487 cData4 :=
  (.fst cData31490)

def cData31492 : TypedTerm cData31487 cData5 :=
  (.bound .zero)

def cData31493 : TypedTerm cData31487 cData4 :=
  (.fst cData31492)

def cData31494 : TypedTerm cData31487 cData4 :=
  (.star cData31493)

def cData31495 : TypedTerm cData31487 cData4 :=
  (.mul cData31491 cData31494)

def cData31496 : TypedTerm cData31487 cData4 :=
  (.snd cData31490)

def cData31497 : TypedTerm cData31487 cData4 :=
  (.snd cData31492)

def cData31498 : TypedTerm cData31487 cData4 :=
  (.star cData31497)

def cData31499 : TypedTerm cData31487 cData4 :=
  (.mul cData31496 cData31498)

def cData31500 : TypedTerm cData31487 cData4 :=
  (.add cData31495 cData31499)

def cData31501 : TypedTerm cData31487 cData4 :=
  (.add cData31489 cData31500)

def cData31502 : TypedTerm cData31487 cData4 :=
  (.mul cData31501 cData31501)

def cData31503 : TypedTerm cData31487 cData4 :=
  (.mul cData31502 cData31501)

def cData31504 : TypedTerm cData31487 cData4 :=
  (.neg cData31500)

def cData31505 : TypedTerm cData31487 cData4 :=
  (.add cData31489 cData31504)

def cData31506 : TypedTerm cData31487 cData4 :=
  (.mul cData31505 cData31505)

def cData31507 : TypedTerm cData31487 cData4 :=
  (.mul cData31506 cData31505)

def cData31508 : TypedTerm cData31487 cData4 :=
  (.inv cData31507)

def cData31509 : TypedTerm cData31487 cData4 :=
  (.ite cData31488 cData31503 cData31508)

def cData31510 : TypedTerm cData31435 cData6 :=
  (.lam cData31509)

def cData31511 : TypedTerm cData28800 cData7 :=
  (.lam cData31510)

def cData31512 : TypedFormula cData28800 :=
  (.eq cData31486 cData31511)

def cData31513 : TypedTerm cData28800 cData4 :=
  (.star cData31483)

def cData31514 : TypedTerm cData28800 cData4 :=
  (.mul cData31513 cData31483)

def cData31515 : TypedTerm cData28800 cData4 :=
  .one

def cData31516 : TypedFormula cData28800 :=
  (.eq cData31514 cData31515)

def cData31517 : TypedTerm cData28800 cData4 :=
  (.mul cData31468 cData31467)

def cData31518 : TypedTerm cData28800 cData4 :=
  (.mul cData31473 cData31472)

def cData31519 : TypedTerm cData28800 cData4 :=
  (.add cData31517 cData31518)

def cData31520 : TypedFormula cData28800 :=
  (.eq cData31519 cData31515)

def cData31521 : TypedFormula cData28800 :=
  (.conj cData31516 cData31520)

def cData31522 : TypedFormula cData28800 :=
  (.conj cData31512 cData31521)

def cData31523 : List Ty :=
  [cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31524 : List Ty :=
  [cData16, cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31525 : TypedTerm cData31524 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData31526 : TypedTerm cData31524 cData11 :=
  (.snd cData31525)

def cData31527 : TypedTerm cData31524 cData10 :=
  (.snd cData31526)

def cData31528 : TypedTerm cData31524 cData9 :=
  (.snd cData31527)

def cData31529 : TypedTerm cData31524 cData8 :=
  (.bound (.succ .zero))

def cData31530 : TypedTerm cData31524 cData6 :=
  (.app cData31528 cData31529)

def cData31531 : List Ty :=
  [cData5, cData16, cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31532 : TypedTerm cData31531 cData16 :=
  (.bound (.succ .zero))

def cData31533 : List Ty :=
  [cData15, cData5, cData16, cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31534 : TypedTerm cData31533 cData15 :=
  (.bound .zero)

def cData31535 : TypedTerm cData31533 cData4 :=
  (.fst cData31534)

def cData31536 : TypedTerm cData31533 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData31537 : TypedTerm cData31533 cData4 :=
  .one

def cData31538 : TypedTerm cData31533 cData5 :=
  (.bound (.succ .zero))

def cData31539 : TypedTerm cData31533 cData4 :=
  (.fst cData31538)

def cData31540 : TypedTerm cData31533 cData5 :=
  (.snd cData31534)

def cData31541 : TypedTerm cData31533 cData4 :=
  (.fst cData31540)

def cData31542 : TypedTerm cData31533 cData4 :=
  (.star cData31541)

def cData31543 : TypedTerm cData31533 cData4 :=
  (.mul cData31539 cData31542)

def cData31544 : TypedTerm cData31533 cData4 :=
  (.snd cData31538)

def cData31545 : TypedTerm cData31533 cData4 :=
  (.snd cData31540)

def cData31546 : TypedTerm cData31533 cData4 :=
  (.star cData31545)

def cData31547 : TypedTerm cData31533 cData4 :=
  (.mul cData31544 cData31546)

def cData31548 : TypedTerm cData31533 cData4 :=
  (.add cData31543 cData31547)

def cData31549 : TypedTerm cData31533 cData4 :=
  (.add cData31537 cData31548)

def cData31550 : TypedTerm cData31533 cData4 :=
  (.mul cData31549 cData31549)

def cData31551 : TypedTerm cData31533 cData4 :=
  (.mul cData31550 cData31549)

def cData31552 : TypedTerm cData31533 cData4 :=
  (.neg cData31548)

def cData31553 : TypedTerm cData31533 cData4 :=
  (.add cData31537 cData31552)

def cData31554 : TypedTerm cData31533 cData4 :=
  (.mul cData31553 cData31553)

def cData31555 : TypedTerm cData31533 cData4 :=
  (.mul cData31554 cData31553)

def cData31556 : TypedTerm cData31533 cData4 :=
  (.inv cData31555)

def cData31557 : TypedTerm cData31533 cData4 :=
  (.ite cData31536 cData31551 cData31556)

def cData31558 : TypedTerm cData31533 cData4 :=
  (.mul cData31535 cData31557)

def cData31559 : TypedTerm cData31531 cData4 :=
  (.sum cData31532 cData31558)

def cData31560 : TypedTerm cData31524 cData6 :=
  (.lam cData31559)

def cData31561 : TypedFormula cData31524 :=
  (.eq cData31530 cData31560)

def cData31562 : TypedFormula cData31523 :=
  (.ex cData16 cData31561)

def cData31563 : TypedFormula cData28800 :=
  (.all cData8 cData31562)

def cData31564 : TypedTerm cData31524 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31565 : TypedTerm cData31524 cData12 :=
  (.snd cData31564)

def cData31566 : TypedTerm cData31524 cData11 :=
  (.snd cData31565)

def cData31567 : TypedTerm cData31524 cData10 :=
  (.snd cData31566)

def cData31568 : TypedTerm cData31524 cData9 :=
  (.snd cData31567)

def cData31569 : TypedTerm cData31524 cData6 :=
  (.app cData31568 cData31529)

def cData31570 : TypedTerm cData31533 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData31571 : TypedTerm cData31533 cData4 :=
  (.ite cData31570 cData31551 cData31556)

def cData31572 : TypedTerm cData31533 cData4 :=
  (.mul cData31535 cData31571)

def cData31573 : TypedTerm cData31531 cData4 :=
  (.sum cData31532 cData31572)

def cData31574 : TypedTerm cData31524 cData6 :=
  (.lam cData31573)

def cData31575 : TypedFormula cData31524 :=
  (.eq cData31569 cData31574)

def cData31576 : TypedFormula cData31523 :=
  (.ex cData16 cData31575)

def cData31577 : TypedFormula cData28800 :=
  (.all cData8 cData31576)

def cData31578 : TypedTerm cData28800 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31579 : TypedTerm cData28800 cData7 :=
  (.fst cData31578)

def cData31580 : TypedTerm cData31487 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData31581 : TypedTerm cData31487 cData4 :=
  (.ite cData31580 cData31503 cData31508)

def cData31582 : TypedTerm cData31435 cData6 :=
  (.lam cData31581)

def cData31583 : TypedTerm cData28800 cData7 :=
  (.lam cData31582)

def cData31584 : TypedFormula cData28800 :=
  (.eq cData31579 cData31583)

def cData31585 : TypedTerm cData28800 cData11 :=
  (.snd cData31578)

def cData31586 : TypedTerm cData28800 cData4 :=
  (.fst cData31585)

def cData31587 : TypedTerm cData28800 cData4 :=
  (.star cData31586)

def cData31588 : TypedTerm cData28800 cData4 :=
  (.mul cData31587 cData31586)

def cData31589 : TypedFormula cData28800 :=
  (.eq cData31588 cData31515)

def cData31590 : TypedTerm cData28800 cData10 :=
  (.snd cData31585)

def cData31591 : TypedTerm cData28800 cData5 :=
  (.fst cData31590)

def cData31592 : TypedTerm cData28800 cData4 :=
  (.fst cData31591)

def cData31593 : TypedTerm cData28800 cData4 :=
  (.star cData31592)

def cData31594 : TypedTerm cData28800 cData4 :=
  (.mul cData31593 cData31592)

def cData31595 : TypedTerm cData28800 cData4 :=
  (.snd cData31591)

def cData31596 : TypedTerm cData28800 cData4 :=
  (.star cData31595)

def cData31597 : TypedTerm cData28800 cData4 :=
  (.mul cData31596 cData31595)

def cData31598 : TypedTerm cData28800 cData4 :=
  (.add cData31594 cData31597)

def cData31599 : TypedFormula cData28800 :=
  (.eq cData31598 cData31515)

def cData31600 : TypedFormula cData28800 :=
  (.conj cData31589 cData31599)

def cData31601 : TypedFormula cData28800 :=
  (.conj cData31584 cData31600)

def cData31602 : TypedTerm cData31435 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData31603 : TypedTerm cData31435 cData11 :=
  (.snd cData31602)

def cData31604 : TypedTerm cData31435 cData10 :=
  (.snd cData31603)

def cData31605 : TypedTerm cData31435 cData5 :=
  (.fst cData31604)

def cData31606 : TypedTerm cData31435 cData4 :=
  (.fst cData31605)

def cData31607 : TypedTerm cData31435 cData4 :=
  (.star cData31606)

def cData31608 : TypedTerm cData31435 cData5 :=
  (.bound .zero)

def cData31609 : TypedTerm cData31435 cData4 :=
  (.fst cData31608)

def cData31610 : TypedTerm cData31435 cData4 :=
  (.mul cData31607 cData31609)

def cData31611 : TypedTerm cData31435 cData4 :=
  (.snd cData31605)

def cData31612 : TypedTerm cData31435 cData4 :=
  (.star cData31611)

def cData31613 : TypedTerm cData31435 cData4 :=
  (.snd cData31608)

def cData31614 : TypedTerm cData31435 cData4 :=
  (.mul cData31612 cData31613)

def cData31615 : TypedTerm cData31435 cData4 :=
  (.add cData31610 cData31614)

def cData31616 : TypedTerm cData31435 cData4 :=
  .zero

def cData31617 : TypedFormula cData31435 :=
  (.eq cData31615 cData31616)

def cData31618 : TypedTerm cData31435 cData4 :=
  (.mul cData31606 cData31613)

def cData31619 : TypedTerm cData31435 cData4 :=
  (.mul cData31611 cData31609)

def cData31620 : TypedTerm cData31435 cData4 :=
  (.neg cData31619)

def cData31621 : TypedTerm cData31435 cData4 :=
  (.add cData31618 cData31620)

def cData31622 : TypedTerm cData31435 cData4 :=
  (.fst cData31603)

def cData31623 : TypedFormula cData31435 :=
  (.eq cData31621 cData31622)

def cData31624 : TypedFormula cData31435 :=
  (.conj cData31617 cData31623)

def cData31625 : TypedTerm cData31435 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData31626 : TypedTerm cData31435 cData7 :=
  (.fst cData31625)

def cData31627 : List Ty :=
  [cData5, cData5, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31628 : TypedTerm cData31627 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData31629 : TypedTerm cData31627 cData7 :=
  (.fst cData31628)

def cData31630 : TypedTerm cData31627 cData11 :=
  (.snd cData31628)

def cData31631 : TypedTerm cData31627 cData10 :=
  (.snd cData31630)

def cData31632 : TypedTerm cData31627 cData5 :=
  (.fst cData31631)

def cData31633 : TypedTerm cData31627 cData4 :=
  (.fst cData31632)

def cData31634 : TypedTerm cData31627 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData31635 : TypedTerm cData31627 cData4 :=
  (.fst cData31634)

def cData31636 : TypedTerm cData31627 cData4 :=
  (.star cData31635)

def cData31637 : TypedTerm cData31627 cData4 :=
  (.mul cData31633 cData31636)

def cData31638 : TypedTerm cData31627 cData4 :=
  (.star cData31633)

def cData31639 : TypedTerm cData31627 cData4 :=
  (.mul cData31635 cData31638)

def cData31640 : TypedTerm cData31627 cData4 :=
  (.neg cData31639)

def cData31641 : TypedTerm cData31627 cData4 :=
  (.add cData31637 cData31640)

def cData31642 : TypedTerm cData31627 cData4 :=
  (.snd cData31632)

def cData31643 : TypedTerm cData31627 cData4 :=
  (.snd cData31634)

def cData31644 : TypedTerm cData31627 cData4 :=
  (.star cData31643)

def cData31645 : TypedTerm cData31627 cData4 :=
  (.mul cData31642 cData31644)

def cData31646 : TypedTerm cData31627 cData4 :=
  (.star cData31642)

def cData31647 : TypedTerm cData31627 cData4 :=
  (.mul cData31643 cData31646)

def cData31648 : TypedTerm cData31627 cData4 :=
  (.neg cData31647)

def cData31649 : TypedTerm cData31627 cData4 :=
  (.add cData31645 cData31648)

def cData31650 : TypedTerm cData31627 cData4 :=
  (.add cData31641 cData31649)

def cData31651 : TypedTerm cData31627 cData4 :=
  (.add cData31641 cData31650)

def cData31652 : TypedTerm cData31627 cData5 :=
  (.bound (.succ .zero))

def cData31653 : TypedTerm cData31627 cData4 :=
  (.fst cData31652)

def cData31654 : TypedTerm cData31627 cData4 :=
  (.mul cData31651 cData31653)

def cData31655 : TypedTerm cData31627 cData4 :=
  (.mul cData31633 cData31644)

def cData31656 : TypedTerm cData31627 cData4 :=
  (.mul cData31635 cData31646)

def cData31657 : TypedTerm cData31627 cData4 :=
  (.neg cData31656)

def cData31658 : TypedTerm cData31627 cData4 :=
  (.add cData31655 cData31657)

def cData31659 : TypedTerm cData31627 cData4 :=
  (.snd cData31652)

def cData31660 : TypedTerm cData31627 cData4 :=
  (.mul cData31658 cData31659)

def cData31661 : TypedTerm cData31627 cData4 :=
  (.add cData31654 cData31660)

def cData31662 : TypedTerm cData31627 cData4 :=
  (.mul cData31642 cData31636)

def cData31663 : TypedTerm cData31627 cData4 :=
  (.mul cData31643 cData31638)

def cData31664 : TypedTerm cData31627 cData4 :=
  (.neg cData31663)

def cData31665 : TypedTerm cData31627 cData4 :=
  (.add cData31662 cData31664)

def cData31666 : TypedTerm cData31627 cData4 :=
  (.mul cData31665 cData31653)

def cData31667 : TypedTerm cData31627 cData4 :=
  (.add cData31649 cData31650)

def cData31668 : TypedTerm cData31627 cData4 :=
  (.mul cData31667 cData31659)

def cData31669 : TypedTerm cData31627 cData4 :=
  (.add cData31666 cData31668)

def cData31670 : TypedTerm cData31627 cData5 :=
  (.pair cData31661 cData31669)

def cData31671 : TypedTerm cData31627 cData6 :=
  (.app cData31629 cData31670)

def cData31672 : TypedTerm cData31627 cData5 :=
  (.bound .zero)

def cData31673 : TypedTerm cData31627 cData4 :=
  (.fst cData31672)

def cData31674 : TypedTerm cData31627 cData4 :=
  (.mul cData31651 cData31673)

def cData31675 : TypedTerm cData31627 cData4 :=
  (.snd cData31672)

def cData31676 : TypedTerm cData31627 cData4 :=
  (.mul cData31658 cData31675)

def cData31677 : TypedTerm cData31627 cData4 :=
  (.add cData31674 cData31676)

def cData31678 : TypedTerm cData31627 cData4 :=
  (.mul cData31665 cData31673)

def cData31679 : TypedTerm cData31627 cData4 :=
  (.mul cData31667 cData31675)

def cData31680 : TypedTerm cData31627 cData4 :=
  (.add cData31678 cData31679)

def cData31681 : TypedTerm cData31627 cData5 :=
  (.pair cData31677 cData31680)

def cData31682 : TypedTerm cData31627 cData4 :=
  (.app cData31671 cData31681)

def cData31683 : TypedTerm cData31487 cData6 :=
  (.lam cData31682)

def cData31684 : TypedTerm cData31435 cData7 :=
  (.lam cData31683)

def cData31685 : TypedFormula cData31435 :=
  (.eq cData31626 cData31684)

def cData31686 : TypedTerm cData31435 cData12 :=
  (.snd cData31625)

def cData31687 : TypedTerm cData31435 cData7 :=
  (.fst cData31686)

def cData31688 : TypedFormula cData31435 :=
  (.eq cData31687 cData31626)

def cData31689 : TypedTerm cData31435 cData11 :=
  (.snd cData31686)

def cData31690 : TypedTerm cData31435 cData4 :=
  (.fst cData31689)

def cData31691 : TypedFormula cData31435 :=
  (.eq cData31690 cData31622)

def cData31692 : TypedTerm cData31435 cData10 :=
  (.snd cData31689)

def cData31693 : TypedTerm cData31435 cData5 :=
  (.fst cData31692)

def cData31694 : TypedTerm cData31435 cData4 :=
  (.star cData31609)

def cData31695 : TypedTerm cData31435 cData4 :=
  (.mul cData31606 cData31694)

def cData31696 : TypedTerm cData31435 cData4 :=
  (.mul cData31609 cData31607)

def cData31697 : TypedTerm cData31435 cData4 :=
  (.neg cData31696)

def cData31698 : TypedTerm cData31435 cData4 :=
  (.add cData31695 cData31697)

def cData31699 : TypedTerm cData31435 cData4 :=
  (.star cData31613)

def cData31700 : TypedTerm cData31435 cData4 :=
  (.mul cData31611 cData31699)

def cData31701 : TypedTerm cData31435 cData4 :=
  (.mul cData31613 cData31612)

def cData31702 : TypedTerm cData31435 cData4 :=
  (.neg cData31701)

def cData31703 : TypedTerm cData31435 cData4 :=
  (.add cData31700 cData31702)

def cData31704 : TypedTerm cData31435 cData4 :=
  (.add cData31698 cData31703)

def cData31705 : TypedTerm cData31435 cData4 :=
  (.add cData31698 cData31704)

def cData31706 : TypedTerm cData31435 cData4 :=
  (.mul cData31705 cData31606)

def cData31707 : TypedTerm cData31435 cData4 :=
  (.mul cData31606 cData31699)

def cData31708 : TypedTerm cData31435 cData4 :=
  (.mul cData31609 cData31612)

def cData31709 : TypedTerm cData31435 cData4 :=
  (.neg cData31708)

def cData31710 : TypedTerm cData31435 cData4 :=
  (.add cData31707 cData31709)

def cData31711 : TypedTerm cData31435 cData4 :=
  (.mul cData31710 cData31611)

def cData31712 : TypedTerm cData31435 cData4 :=
  (.add cData31706 cData31711)

def cData31713 : TypedTerm cData31435 cData4 :=
  (.mul cData31611 cData31694)

def cData31714 : TypedTerm cData31435 cData4 :=
  (.mul cData31613 cData31607)

def cData31715 : TypedTerm cData31435 cData4 :=
  (.neg cData31714)

def cData31716 : TypedTerm cData31435 cData4 :=
  (.add cData31713 cData31715)

def cData31717 : TypedTerm cData31435 cData4 :=
  (.mul cData31716 cData31606)

def cData31718 : TypedTerm cData31435 cData4 :=
  (.add cData31703 cData31704)

def cData31719 : TypedTerm cData31435 cData4 :=
  (.mul cData31718 cData31611)

def cData31720 : TypedTerm cData31435 cData4 :=
  (.add cData31717 cData31719)

def cData31721 : TypedTerm cData31435 cData5 :=
  (.pair cData31712 cData31720)

def cData31722 : TypedFormula cData31435 :=
  (.eq cData31693 cData31721)

def cData31723 : List Ty :=
  [cData8, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31724 : List Ty :=
  [cData16, cData8, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31725 : TypedTerm cData31724 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData31726 : TypedTerm cData31724 cData11 :=
  (.snd cData31725)

def cData31727 : TypedTerm cData31724 cData10 :=
  (.snd cData31726)

def cData31728 : TypedTerm cData31724 cData9 :=
  (.snd cData31727)

def cData31729 : TypedTerm cData31724 cData8 :=
  (.bound (.succ .zero))

def cData31730 : TypedTerm cData31724 cData6 :=
  (.app cData31728 cData31729)

def cData31731 : List Ty :=
  [cData5, cData16, cData8, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31732 : TypedTerm cData31731 cData16 :=
  (.bound (.succ .zero))

def cData31733 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31734 : TypedTerm cData31733 cData15 :=
  (.bound .zero)

def cData31735 : TypedTerm cData31733 cData4 :=
  (.fst cData31734)

def cData31736 : TypedTerm cData31733 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData31737 : TypedTerm cData31733 cData4 :=
  .one

def cData31738 : TypedTerm cData31733 cData5 :=
  (.bound (.succ .zero))

def cData31739 : TypedTerm cData31733 cData4 :=
  (.fst cData31738)

def cData31740 : TypedTerm cData31733 cData5 :=
  (.snd cData31734)

def cData31741 : TypedTerm cData31733 cData4 :=
  (.fst cData31740)

def cData31742 : TypedTerm cData31733 cData4 :=
  (.star cData31741)

def cData31743 : TypedTerm cData31733 cData4 :=
  (.mul cData31739 cData31742)

def cData31744 : TypedTerm cData31733 cData4 :=
  (.snd cData31738)

def cData31745 : TypedTerm cData31733 cData4 :=
  (.snd cData31740)

def cData31746 : TypedTerm cData31733 cData4 :=
  (.star cData31745)

def cData31747 : TypedTerm cData31733 cData4 :=
  (.mul cData31744 cData31746)

def cData31748 : TypedTerm cData31733 cData4 :=
  (.add cData31743 cData31747)

def cData31749 : TypedTerm cData31733 cData4 :=
  (.add cData31737 cData31748)

def cData31750 : TypedTerm cData31733 cData4 :=
  (.mul cData31749 cData31749)

def cData31751 : TypedTerm cData31733 cData4 :=
  (.mul cData31750 cData31749)

def cData31752 : TypedTerm cData31733 cData4 :=
  (.neg cData31748)

def cData31753 : TypedTerm cData31733 cData4 :=
  (.add cData31737 cData31752)

def cData31754 : TypedTerm cData31733 cData4 :=
  (.mul cData31753 cData31753)

def cData31755 : TypedTerm cData31733 cData4 :=
  (.mul cData31754 cData31753)

def cData31756 : TypedTerm cData31733 cData4 :=
  (.inv cData31755)

def cData31757 : TypedTerm cData31733 cData4 :=
  (.ite cData31736 cData31751 cData31756)

def cData31758 : TypedTerm cData31733 cData4 :=
  (.mul cData31735 cData31757)

def cData31759 : TypedTerm cData31731 cData4 :=
  (.sum cData31732 cData31758)

def cData31760 : TypedTerm cData31724 cData6 :=
  (.lam cData31759)

def cData31761 : TypedFormula cData31724 :=
  (.eq cData31730 cData31760)

def cData31762 : TypedTerm cData31724 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData31763 : TypedTerm cData31724 cData12 :=
  (.snd cData31762)

def cData31764 : TypedTerm cData31724 cData11 :=
  (.snd cData31763)

def cData31765 : TypedTerm cData31724 cData10 :=
  (.snd cData31764)

def cData31766 : TypedTerm cData31724 cData9 :=
  (.snd cData31765)

def cData31767 : TypedTerm cData31724 cData6 :=
  (.app cData31766 cData31729)

def cData31768 : TypedTerm cData31733 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData31769 : TypedTerm cData31733 cData11 :=
  (.snd cData31768)

def cData31770 : TypedTerm cData31733 cData10 :=
  (.snd cData31769)

def cData31771 : TypedTerm cData31733 cData5 :=
  (.fst cData31770)

def cData31772 : TypedTerm cData31733 cData4 :=
  (.fst cData31771)

def cData31773 : TypedTerm cData31733 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData31774 : TypedTerm cData31733 cData4 :=
  (.fst cData31773)

def cData31775 : TypedTerm cData31733 cData4 :=
  (.star cData31774)

def cData31776 : TypedTerm cData31733 cData4 :=
  (.mul cData31772 cData31775)

def cData31777 : TypedTerm cData31733 cData4 :=
  (.star cData31772)

def cData31778 : TypedTerm cData31733 cData4 :=
  (.mul cData31774 cData31777)

def cData31779 : TypedTerm cData31733 cData4 :=
  (.neg cData31778)

def cData31780 : TypedTerm cData31733 cData4 :=
  (.add cData31776 cData31779)

def cData31781 : TypedTerm cData31733 cData4 :=
  (.snd cData31771)

def cData31782 : TypedTerm cData31733 cData4 :=
  (.snd cData31773)

def cData31783 : TypedTerm cData31733 cData4 :=
  (.star cData31782)

def cData31784 : TypedTerm cData31733 cData4 :=
  (.mul cData31781 cData31783)

def cData31785 : TypedTerm cData31733 cData4 :=
  (.star cData31781)

def cData31786 : TypedTerm cData31733 cData4 :=
  (.mul cData31782 cData31785)

def cData31787 : TypedTerm cData31733 cData4 :=
  (.neg cData31786)

def cData31788 : TypedTerm cData31733 cData4 :=
  (.add cData31784 cData31787)

def cData31789 : TypedTerm cData31733 cData4 :=
  (.add cData31780 cData31788)

def cData31790 : TypedTerm cData31733 cData4 :=
  (.add cData31780 cData31789)

def cData31791 : TypedTerm cData31733 cData4 :=
  (.mul cData31790 cData31741)

def cData31792 : TypedTerm cData31733 cData4 :=
  (.mul cData31772 cData31783)

def cData31793 : TypedTerm cData31733 cData4 :=
  (.mul cData31774 cData31785)

def cData31794 : TypedTerm cData31733 cData4 :=
  (.neg cData31793)

def cData31795 : TypedTerm cData31733 cData4 :=
  (.add cData31792 cData31794)

def cData31796 : TypedTerm cData31733 cData4 :=
  (.mul cData31795 cData31745)

def cData31797 : TypedTerm cData31733 cData4 :=
  (.add cData31791 cData31796)

def cData31798 : TypedTerm cData31733 cData4 :=
  (.mul cData31781 cData31775)

def cData31799 : TypedTerm cData31733 cData4 :=
  (.mul cData31782 cData31777)

def cData31800 : TypedTerm cData31733 cData4 :=
  (.neg cData31799)

def cData31801 : TypedTerm cData31733 cData4 :=
  (.add cData31798 cData31800)

def cData31802 : TypedTerm cData31733 cData4 :=
  (.mul cData31801 cData31741)

def cData31803 : TypedTerm cData31733 cData4 :=
  (.add cData31788 cData31789)

def cData31804 : TypedTerm cData31733 cData4 :=
  (.mul cData31803 cData31745)

def cData31805 : TypedTerm cData31733 cData4 :=
  (.add cData31802 cData31804)

def cData31806 : TypedTerm cData31733 cData5 :=
  (.pair cData31797 cData31805)

def cData31807 : TypedTerm cData31733 cData4 :=
  (.fst cData31806)

def cData31808 : TypedTerm cData31733 cData4 :=
  (.star cData31807)

def cData31809 : TypedTerm cData31733 cData4 :=
  (.mul cData31739 cData31808)

def cData31810 : TypedTerm cData31733 cData4 :=
  (.snd cData31806)

def cData31811 : TypedTerm cData31733 cData4 :=
  (.star cData31810)

def cData31812 : TypedTerm cData31733 cData4 :=
  (.mul cData31744 cData31811)

def cData31813 : TypedTerm cData31733 cData4 :=
  (.add cData31809 cData31812)

def cData31814 : TypedTerm cData31733 cData4 :=
  (.add cData31737 cData31813)

def cData31815 : TypedTerm cData31733 cData4 :=
  (.mul cData31814 cData31814)

def cData31816 : TypedTerm cData31733 cData4 :=
  (.mul cData31815 cData31814)

def cData31817 : TypedTerm cData31733 cData4 :=
  (.neg cData31813)

def cData31818 : TypedTerm cData31733 cData4 :=
  (.add cData31737 cData31817)

def cData31819 : TypedTerm cData31733 cData4 :=
  (.mul cData31818 cData31818)

def cData31820 : TypedTerm cData31733 cData4 :=
  (.mul cData31819 cData31818)

def cData31821 : TypedTerm cData31733 cData4 :=
  (.inv cData31820)

def cData31822 : TypedTerm cData31733 cData4 :=
  (.ite cData31736 cData31816 cData31821)

def cData31823 : TypedTerm cData31733 cData4 :=
  (.mul cData31735 cData31822)

def cData31824 : TypedTerm cData31731 cData4 :=
  (.sum cData31732 cData31823)

def cData31825 : TypedTerm cData31724 cData6 :=
  (.lam cData31824)

def cData31826 : TypedFormula cData31724 :=
  (.eq cData31767 cData31825)

def cData31827 : TypedFormula cData31724 :=
  (.imp cData31761 cData31826)

def cData31828 : TypedFormula cData31723 :=
  (.all cData16 cData31827)

def cData31829 : TypedFormula cData31435 :=
  (.all cData8 cData31828)

def cData31830 : TypedFormula cData31435 :=
  (.conj cData31722 cData31829)

def cData31831 : TypedFormula cData31435 :=
  (.conj cData31691 cData31830)

def cData31832 : TypedFormula cData31435 :=
  (.conj cData31688 cData31831)

def cData31833 : TypedFormula cData31435 :=
  (.conj cData31685 cData31832)

def cData31834 : TypedFormula cData31435 :=
  (.conj cData31624 cData31833)

def cData31835 : TypedFormula cData28800 :=
  (.ex cData5 cData31834)

def cData31836 : TypedFormula cData28800 :=
  (.conj cData31601 cData31835)

def cData31837 : TypedFormula cData28800 :=
  (.conj cData31577 cData31836)

def cData31838 : TypedTerm cData28800 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData31839 : TypedTerm cData28800 cData4 :=
  (.fst cData31838)

def cData31840 : TypedTerm cData28800 cData4 :=
  (.mul cData31593 cData31839)

def cData31841 : TypedTerm cData28800 cData4 :=
  (.snd cData31838)

def cData31842 : TypedTerm cData28800 cData4 :=
  (.mul cData31596 cData31841)

def cData31843 : TypedTerm cData28800 cData4 :=
  (.add cData31840 cData31842)

def cData31844 : TypedFormula cData28800 :=
  (.eq cData31843 cData31477)

def cData31845 : TypedTerm cData28800 cData4 :=
  (.mul cData31592 cData31841)

def cData31846 : TypedTerm cData28800 cData4 :=
  (.mul cData31595 cData31839)

def cData31847 : TypedTerm cData28800 cData4 :=
  (.neg cData31846)

def cData31848 : TypedTerm cData28800 cData4 :=
  (.add cData31845 cData31847)

def cData31849 : TypedFormula cData28800 :=
  (.eq cData31848 cData31586)

def cData31850 : TypedFormula cData28800 :=
  (.conj cData31844 cData31849)

def cData31851 : TypedTerm cData31435 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31852 : TypedFormula cData31435 :=
  (.eq cData31608 cData31851)

def cData31853 : TypedFormula cData31435 :=
  (.imp cData31624 cData31852)

def cData31854 : TypedFormula cData28800 :=
  (.all cData5 cData31853)

def cData31855 : TypedFormula cData28800 :=
  (.conj cData31850 cData31854)

def cData31856 : TypedTerm cData31524 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData31857 : TypedTerm cData31524 cData11 :=
  (.snd cData31856)

def cData31858 : TypedTerm cData31524 cData10 :=
  (.snd cData31857)

def cData31859 : TypedTerm cData31524 cData9 :=
  (.snd cData31858)

def cData31860 : TypedTerm cData31524 cData6 :=
  (.app cData31859 cData31529)

def cData31861 : TypedFormula cData31524 :=
  (.eq cData31860 cData31574)

def cData31862 : TypedFormula cData31523 :=
  (.ex cData16 cData31861)

def cData31863 : TypedFormula cData28800 :=
  (.all cData8 cData31862)

def cData31864 : TypedFormula cData28800 :=
  (.conj cData31863 cData31601)

def cData31865 : List (TypedFormula cData28800) :=
  [cData31465, cData31485, cData31522, cData31563, cData31837, cData31855, cData31864]

def cData31866 : TypedTerm cData28802 cData4 :=
  (.fst cData28819)

def cData31867 : TypedTerm cData28802 cData5 :=
  (.snd cData28819)

def cData31868 : TypedTerm cData28802 cData4 :=
  (.fst cData31867)

def cData31869 : TypedTerm cData28802 cData4 :=
  (.star cData31868)

def cData31870 : TypedTerm cData28802 cData4 :=
  (.mul cData28824 cData31869)

def cData31871 : TypedTerm cData28802 cData4 :=
  (.snd cData31867)

def cData31872 : TypedTerm cData28802 cData4 :=
  (.star cData31871)

def cData31873 : TypedTerm cData28802 cData4 :=
  (.mul cData28827 cData31872)

def cData31874 : TypedTerm cData28802 cData4 :=
  (.add cData31870 cData31873)

def cData31875 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData31874)

def cData31876 : TypedTerm cData28802 cData4 :=
  (.mul cData31875 cData31875)

def cData31877 : TypedTerm cData28802 cData4 :=
  (.mul cData31876 cData31875)

def cData31878 : TypedTerm cData28802 cData4 :=
  (.neg cData31874)

def cData31879 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData31878)

def cData31880 : TypedTerm cData28802 cData4 :=
  (.mul cData31879 cData31879)

def cData31881 : TypedTerm cData28802 cData4 :=
  (.mul cData31880 cData31879)

def cData31882 : TypedTerm cData28802 cData4 :=
  (.inv cData31881)

def cData31883 : TypedTerm cData28802 cData4 :=
  (.ite cData28821 cData31877 cData31882)

def cData31884 : TypedTerm cData28802 cData4 :=
  (.mul cData31866 cData31883)

def cData31885 : TypedTerm cData28800 cData4 :=
  (.sum cData28801 cData31884)

def cData31886 : TypedFormula cData28800 :=
  (.eq cData28841 cData31885)

def cProof378 : P :=
  (.rule (.inr (.sumMap (.prod .scalar (.prod .scalar .scalar)) (.bound 0) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))))))))))

theorem cAccepted378 : checkTyped inferRule cData28800 cData31865 cData31886 cProof378 = true :=
  by decide +kernel

def cData31887 : TypedFormula cData28800 :=
  (.eq cData31885 cData28868)

def cData31888 : TypedFormula cData28802 :=
  (.eq cData31884 cData28867)

def cData31889 : TypedFormula cData28800 :=
  (.all cData15 cData31888)

def cData31890 : TypedFormula cData28800 :=
  (.imp cData31889 cData31887)

def cProof379 : P :=
  (.rule (.inr (.sumCongruence (.prod .scalar (.prod .scalar .scalar)) (.bound 0) (.mul (.fst (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))))))))))

theorem cAccepted379 : checkTyped inferRule cData28800 cData31865 cData31890 cProof379 = true :=
  by decide +kernel

def cData31891 : TypedTerm cData28802 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData31892 : TypedTerm cData28802 cData11 :=
  (.snd cData31891)

def cData31893 : TypedTerm cData28802 cData10 :=
  (.snd cData31892)

def cData31894 : TypedTerm cData28802 cData9 :=
  (.snd cData31893)

def cData31895 : TypedTerm cData28802 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData31896 : TypedTerm cData28802 cData6 :=
  (.app cData31894 cData31895)

def cData31897 : List Ty :=
  [cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31898 : TypedTerm cData31897 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData31899 : List Ty :=
  [cData15, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31900 : TypedTerm cData31899 cData15 :=
  (.bound .zero)

def cData31901 : TypedTerm cData31899 cData4 :=
  (.fst cData31900)

def cData31902 : TypedTerm cData31899 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31903 : TypedTerm cData31899 cData4 :=
  .one

def cData31904 : TypedTerm cData31899 cData5 :=
  (.bound (.succ .zero))

def cData31905 : TypedTerm cData31899 cData4 :=
  (.fst cData31904)

def cData31906 : TypedTerm cData31899 cData5 :=
  (.snd cData31900)

def cData31907 : TypedTerm cData31899 cData4 :=
  (.fst cData31906)

def cData31908 : TypedTerm cData31899 cData4 :=
  (.star cData31907)

def cData31909 : TypedTerm cData31899 cData4 :=
  (.mul cData31905 cData31908)

def cData31910 : TypedTerm cData31899 cData4 :=
  (.snd cData31904)

def cData31911 : TypedTerm cData31899 cData4 :=
  (.snd cData31906)

def cData31912 : TypedTerm cData31899 cData4 :=
  (.star cData31911)

def cData31913 : TypedTerm cData31899 cData4 :=
  (.mul cData31910 cData31912)

def cData31914 : TypedTerm cData31899 cData4 :=
  (.add cData31909 cData31913)

def cData31915 : TypedTerm cData31899 cData4 :=
  (.add cData31903 cData31914)

def cData31916 : TypedTerm cData31899 cData4 :=
  (.mul cData31915 cData31915)

def cData31917 : TypedTerm cData31899 cData4 :=
  (.mul cData31916 cData31915)

def cData31918 : TypedTerm cData31899 cData4 :=
  (.neg cData31914)

def cData31919 : TypedTerm cData31899 cData4 :=
  (.add cData31903 cData31918)

def cData31920 : TypedTerm cData31899 cData4 :=
  (.mul cData31919 cData31919)

def cData31921 : TypedTerm cData31899 cData4 :=
  (.mul cData31920 cData31919)

def cData31922 : TypedTerm cData31899 cData4 :=
  (.inv cData31921)

def cData31923 : TypedTerm cData31899 cData4 :=
  (.ite cData31902 cData31917 cData31922)

def cData31924 : TypedTerm cData31899 cData4 :=
  (.mul cData31901 cData31923)

def cData31925 : TypedTerm cData31897 cData4 :=
  (.sum cData31898 cData31924)

def cData31926 : TypedTerm cData28802 cData6 :=
  (.lam cData31925)

def cData31927 : TypedFormula cData28802 :=
  (.eq cData31896 cData31926)

def cData31928 : TypedTerm cData28802 cData5 :=
  (.fst cData31893)

def cData31929 : TypedTerm cData28802 cData4 :=
  (.fst cData31928)

def cData31930 : TypedTerm cData28802 cData4 :=
  (.star cData31929)

def cData31931 : TypedTerm cData28802 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData31932 : TypedTerm cData28802 cData4 :=
  (.fst cData31931)

def cData31933 : TypedTerm cData28802 cData4 :=
  (.mul cData31930 cData31932)

def cData31934 : TypedTerm cData28802 cData4 :=
  (.snd cData31928)

def cData31935 : TypedTerm cData28802 cData4 :=
  (.star cData31934)

def cData31936 : TypedTerm cData28802 cData4 :=
  (.snd cData31931)

def cData31937 : TypedTerm cData28802 cData4 :=
  (.mul cData31935 cData31936)

def cData31938 : TypedTerm cData28802 cData4 :=
  (.add cData31933 cData31937)

def cData31939 : TypedTerm cData28802 cData4 :=
  .zero

def cData31940 : TypedFormula cData28802 :=
  (.eq cData31938 cData31939)

def cData31941 : TypedTerm cData28802 cData4 :=
  (.mul cData31929 cData31936)

def cData31942 : TypedTerm cData28802 cData4 :=
  (.mul cData31934 cData31932)

def cData31943 : TypedTerm cData28802 cData4 :=
  (.neg cData31942)

def cData31944 : TypedTerm cData28802 cData4 :=
  (.add cData31941 cData31943)

def cData31945 : TypedTerm cData28802 cData4 :=
  (.fst cData31892)

def cData31946 : TypedFormula cData28802 :=
  (.eq cData31944 cData31945)

def cData31947 : TypedFormula cData28802 :=
  (.conj cData31940 cData31946)

def cData31948 : TypedTerm cData28802 cData7 :=
  (.fst cData31891)

def cData31949 : List Ty :=
  [cData5, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31950 : TypedTerm cData31949 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData31951 : TypedTerm cData31949 cData4 :=
  .one

def cData31952 : TypedTerm cData31949 cData5 :=
  (.bound (.succ .zero))

def cData31953 : TypedTerm cData31949 cData4 :=
  (.fst cData31952)

def cData31954 : TypedTerm cData31949 cData5 :=
  (.bound .zero)

def cData31955 : TypedTerm cData31949 cData4 :=
  (.fst cData31954)

def cData31956 : TypedTerm cData31949 cData4 :=
  (.star cData31955)

def cData31957 : TypedTerm cData31949 cData4 :=
  (.mul cData31953 cData31956)

def cData31958 : TypedTerm cData31949 cData4 :=
  (.snd cData31952)

def cData31959 : TypedTerm cData31949 cData4 :=
  (.snd cData31954)

def cData31960 : TypedTerm cData31949 cData4 :=
  (.star cData31959)

def cData31961 : TypedTerm cData31949 cData4 :=
  (.mul cData31958 cData31960)

def cData31962 : TypedTerm cData31949 cData4 :=
  (.add cData31957 cData31961)

def cData31963 : TypedTerm cData31949 cData4 :=
  (.add cData31951 cData31962)

def cData31964 : TypedTerm cData31949 cData4 :=
  (.mul cData31963 cData31963)

def cData31965 : TypedTerm cData31949 cData4 :=
  (.mul cData31964 cData31963)

def cData31966 : TypedTerm cData31949 cData4 :=
  (.neg cData31962)

def cData31967 : TypedTerm cData31949 cData4 :=
  (.add cData31951 cData31966)

def cData31968 : TypedTerm cData31949 cData4 :=
  (.mul cData31967 cData31967)

def cData31969 : TypedTerm cData31949 cData4 :=
  (.mul cData31968 cData31967)

def cData31970 : TypedTerm cData31949 cData4 :=
  (.inv cData31969)

def cData31971 : TypedTerm cData31949 cData4 :=
  (.ite cData31950 cData31965 cData31970)

def cData31972 : TypedTerm cData31897 cData6 :=
  (.lam cData31971)

def cData31973 : TypedTerm cData28802 cData7 :=
  (.lam cData31972)

def cData31974 : TypedFormula cData28802 :=
  (.eq cData31948 cData31973)

def cData31975 : TypedTerm cData28802 cData4 :=
  (.star cData31945)

def cData31976 : TypedTerm cData28802 cData4 :=
  (.mul cData31975 cData31945)

def cData31977 : TypedFormula cData28802 :=
  (.eq cData31976 cData28822)

def cData31978 : TypedTerm cData28802 cData4 :=
  (.mul cData31930 cData31929)

def cData31979 : TypedTerm cData28802 cData4 :=
  (.mul cData31935 cData31934)

def cData31980 : TypedTerm cData28802 cData4 :=
  (.add cData31978 cData31979)

def cData31981 : TypedFormula cData28802 :=
  (.eq cData31980 cData28822)

def cData31982 : TypedFormula cData28802 :=
  (.conj cData31977 cData31981)

def cData31983 : TypedFormula cData28802 :=
  (.conj cData31974 cData31982)

def cData31984 : List Ty :=
  [cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31985 : List Ty :=
  [cData16, cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31986 : TypedTerm cData31985 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData31987 : TypedTerm cData31985 cData11 :=
  (.snd cData31986)

def cData31988 : TypedTerm cData31985 cData10 :=
  (.snd cData31987)

def cData31989 : TypedTerm cData31985 cData9 :=
  (.snd cData31988)

def cData31990 : TypedTerm cData31985 cData8 :=
  (.bound (.succ .zero))

def cData31991 : TypedTerm cData31985 cData6 :=
  (.app cData31989 cData31990)

def cData31992 : List Ty :=
  [cData5, cData16, cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31993 : TypedTerm cData31992 cData16 :=
  (.bound (.succ .zero))

def cData31994 : List Ty :=
  [cData15, cData5, cData16, cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData31995 : TypedTerm cData31994 cData15 :=
  (.bound .zero)

def cData31996 : TypedTerm cData31994 cData4 :=
  (.fst cData31995)

def cData31997 : TypedTerm cData31994 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData31998 : TypedTerm cData31994 cData4 :=
  .one

def cData31999 : TypedTerm cData31994 cData5 :=
  (.bound (.succ .zero))

def cData32000 : TypedTerm cData31994 cData4 :=
  (.fst cData31999)

def cData32001 : TypedTerm cData31994 cData5 :=
  (.snd cData31995)

def cData32002 : TypedTerm cData31994 cData4 :=
  (.fst cData32001)

def cData32003 : TypedTerm cData31994 cData4 :=
  (.star cData32002)

def cData32004 : TypedTerm cData31994 cData4 :=
  (.mul cData32000 cData32003)

def cData32005 : TypedTerm cData31994 cData4 :=
  (.snd cData31999)

def cData32006 : TypedTerm cData31994 cData4 :=
  (.snd cData32001)

def cData32007 : TypedTerm cData31994 cData4 :=
  (.star cData32006)

def cData32008 : TypedTerm cData31994 cData4 :=
  (.mul cData32005 cData32007)

def cData32009 : TypedTerm cData31994 cData4 :=
  (.add cData32004 cData32008)

def cData32010 : TypedTerm cData31994 cData4 :=
  (.add cData31998 cData32009)

def cData32011 : TypedTerm cData31994 cData4 :=
  (.mul cData32010 cData32010)

def cData32012 : TypedTerm cData31994 cData4 :=
  (.mul cData32011 cData32010)

def cData32013 : TypedTerm cData31994 cData4 :=
  (.neg cData32009)

def cData32014 : TypedTerm cData31994 cData4 :=
  (.add cData31998 cData32013)

def cData32015 : TypedTerm cData31994 cData4 :=
  (.mul cData32014 cData32014)

def cData32016 : TypedTerm cData31994 cData4 :=
  (.mul cData32015 cData32014)

def cData32017 : TypedTerm cData31994 cData4 :=
  (.inv cData32016)

def cData32018 : TypedTerm cData31994 cData4 :=
  (.ite cData31997 cData32012 cData32017)

def cData32019 : TypedTerm cData31994 cData4 :=
  (.mul cData31996 cData32018)

def cData32020 : TypedTerm cData31992 cData4 :=
  (.sum cData31993 cData32019)

def cData32021 : TypedTerm cData31985 cData6 :=
  (.lam cData32020)

def cData32022 : TypedFormula cData31985 :=
  (.eq cData31991 cData32021)

def cData32023 : TypedFormula cData31984 :=
  (.ex cData16 cData32022)

def cData32024 : TypedFormula cData28802 :=
  (.all cData8 cData32023)

def cData32025 : TypedTerm cData31985 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData32026 : TypedTerm cData31985 cData12 :=
  (.snd cData32025)

def cData32027 : TypedTerm cData31985 cData11 :=
  (.snd cData32026)

def cData32028 : TypedTerm cData31985 cData10 :=
  (.snd cData32027)

def cData32029 : TypedTerm cData31985 cData9 :=
  (.snd cData32028)

def cData32030 : TypedTerm cData31985 cData6 :=
  (.app cData32029 cData31990)

def cData32031 : TypedTerm cData31994 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData32032 : TypedTerm cData31994 cData4 :=
  (.ite cData32031 cData32012 cData32017)

def cData32033 : TypedTerm cData31994 cData4 :=
  (.mul cData31996 cData32032)

def cData32034 : TypedTerm cData31992 cData4 :=
  (.sum cData31993 cData32033)

def cData32035 : TypedTerm cData31985 cData6 :=
  (.lam cData32034)

def cData32036 : TypedFormula cData31985 :=
  (.eq cData32030 cData32035)

def cData32037 : TypedFormula cData31984 :=
  (.ex cData16 cData32036)

def cData32038 : TypedFormula cData28802 :=
  (.all cData8 cData32037)

def cData32039 : TypedTerm cData28802 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData32040 : TypedTerm cData28802 cData7 :=
  (.fst cData32039)

def cData32041 : TypedTerm cData31949 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData32042 : TypedTerm cData31949 cData4 :=
  (.ite cData32041 cData31965 cData31970)

def cData32043 : TypedTerm cData31897 cData6 :=
  (.lam cData32042)

def cData32044 : TypedTerm cData28802 cData7 :=
  (.lam cData32043)

def cData32045 : TypedFormula cData28802 :=
  (.eq cData32040 cData32044)

def cData32046 : TypedTerm cData28802 cData11 :=
  (.snd cData32039)

def cData32047 : TypedTerm cData28802 cData4 :=
  (.fst cData32046)

def cData32048 : TypedTerm cData28802 cData4 :=
  (.star cData32047)

def cData32049 : TypedTerm cData28802 cData4 :=
  (.mul cData32048 cData32047)

def cData32050 : TypedFormula cData28802 :=
  (.eq cData32049 cData28822)

def cData32051 : TypedTerm cData28802 cData10 :=
  (.snd cData32046)

def cData32052 : TypedTerm cData28802 cData5 :=
  (.fst cData32051)

def cData32053 : TypedTerm cData28802 cData4 :=
  (.fst cData32052)

def cData32054 : TypedTerm cData28802 cData4 :=
  (.star cData32053)

def cData32055 : TypedTerm cData28802 cData4 :=
  (.mul cData32054 cData32053)

def cData32056 : TypedTerm cData28802 cData4 :=
  (.snd cData32052)

def cData32057 : TypedTerm cData28802 cData4 :=
  (.star cData32056)

def cData32058 : TypedTerm cData28802 cData4 :=
  (.mul cData32057 cData32056)

def cData32059 : TypedTerm cData28802 cData4 :=
  (.add cData32055 cData32058)

def cData32060 : TypedFormula cData28802 :=
  (.eq cData32059 cData28822)

def cData32061 : TypedFormula cData28802 :=
  (.conj cData32050 cData32060)

def cData32062 : TypedFormula cData28802 :=
  (.conj cData32045 cData32061)

def cData32063 : TypedTerm cData31897 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData32064 : TypedTerm cData31897 cData11 :=
  (.snd cData32063)

def cData32065 : TypedTerm cData31897 cData10 :=
  (.snd cData32064)

def cData32066 : TypedTerm cData31897 cData5 :=
  (.fst cData32065)

def cData32067 : TypedTerm cData31897 cData4 :=
  (.fst cData32066)

def cData32068 : TypedTerm cData31897 cData4 :=
  (.star cData32067)

def cData32069 : TypedTerm cData31897 cData5 :=
  (.bound .zero)

def cData32070 : TypedTerm cData31897 cData4 :=
  (.fst cData32069)

def cData32071 : TypedTerm cData31897 cData4 :=
  (.mul cData32068 cData32070)

def cData32072 : TypedTerm cData31897 cData4 :=
  (.snd cData32066)

def cData32073 : TypedTerm cData31897 cData4 :=
  (.star cData32072)

def cData32074 : TypedTerm cData31897 cData4 :=
  (.snd cData32069)

def cData32075 : TypedTerm cData31897 cData4 :=
  (.mul cData32073 cData32074)

def cData32076 : TypedTerm cData31897 cData4 :=
  (.add cData32071 cData32075)

def cData32077 : TypedTerm cData31897 cData4 :=
  .zero

def cData32078 : TypedFormula cData31897 :=
  (.eq cData32076 cData32077)

def cData32079 : TypedTerm cData31897 cData4 :=
  (.mul cData32067 cData32074)

def cData32080 : TypedTerm cData31897 cData4 :=
  (.mul cData32072 cData32070)

def cData32081 : TypedTerm cData31897 cData4 :=
  (.neg cData32080)

def cData32082 : TypedTerm cData31897 cData4 :=
  (.add cData32079 cData32081)

def cData32083 : TypedTerm cData31897 cData4 :=
  (.fst cData32064)

def cData32084 : TypedFormula cData31897 :=
  (.eq cData32082 cData32083)

def cData32085 : TypedFormula cData31897 :=
  (.conj cData32078 cData32084)

def cData32086 : TypedTerm cData31897 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData32087 : TypedTerm cData31897 cData7 :=
  (.fst cData32086)

def cData32088 : List Ty :=
  [cData5, cData5, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32089 : TypedTerm cData32088 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData32090 : TypedTerm cData32088 cData7 :=
  (.fst cData32089)

def cData32091 : TypedTerm cData32088 cData11 :=
  (.snd cData32089)

def cData32092 : TypedTerm cData32088 cData10 :=
  (.snd cData32091)

def cData32093 : TypedTerm cData32088 cData5 :=
  (.fst cData32092)

def cData32094 : TypedTerm cData32088 cData4 :=
  (.fst cData32093)

def cData32095 : TypedTerm cData32088 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData32096 : TypedTerm cData32088 cData4 :=
  (.fst cData32095)

def cData32097 : TypedTerm cData32088 cData4 :=
  (.star cData32096)

def cData32098 : TypedTerm cData32088 cData4 :=
  (.mul cData32094 cData32097)

def cData32099 : TypedTerm cData32088 cData4 :=
  (.star cData32094)

def cData32100 : TypedTerm cData32088 cData4 :=
  (.mul cData32096 cData32099)

def cData32101 : TypedTerm cData32088 cData4 :=
  (.neg cData32100)

def cData32102 : TypedTerm cData32088 cData4 :=
  (.add cData32098 cData32101)

def cData32103 : TypedTerm cData32088 cData4 :=
  (.snd cData32093)

def cData32104 : TypedTerm cData32088 cData4 :=
  (.snd cData32095)

def cData32105 : TypedTerm cData32088 cData4 :=
  (.star cData32104)

def cData32106 : TypedTerm cData32088 cData4 :=
  (.mul cData32103 cData32105)

def cData32107 : TypedTerm cData32088 cData4 :=
  (.star cData32103)

def cData32108 : TypedTerm cData32088 cData4 :=
  (.mul cData32104 cData32107)

def cData32109 : TypedTerm cData32088 cData4 :=
  (.neg cData32108)

def cData32110 : TypedTerm cData32088 cData4 :=
  (.add cData32106 cData32109)

def cData32111 : TypedTerm cData32088 cData4 :=
  (.add cData32102 cData32110)

def cData32112 : TypedTerm cData32088 cData4 :=
  (.add cData32102 cData32111)

def cData32113 : TypedTerm cData32088 cData5 :=
  (.bound (.succ .zero))

def cData32114 : TypedTerm cData32088 cData4 :=
  (.fst cData32113)

def cData32115 : TypedTerm cData32088 cData4 :=
  (.mul cData32112 cData32114)

def cData32116 : TypedTerm cData32088 cData4 :=
  (.mul cData32094 cData32105)

def cData32117 : TypedTerm cData32088 cData4 :=
  (.mul cData32096 cData32107)

def cData32118 : TypedTerm cData32088 cData4 :=
  (.neg cData32117)

def cData32119 : TypedTerm cData32088 cData4 :=
  (.add cData32116 cData32118)

def cData32120 : TypedTerm cData32088 cData4 :=
  (.snd cData32113)

def cData32121 : TypedTerm cData32088 cData4 :=
  (.mul cData32119 cData32120)

def cData32122 : TypedTerm cData32088 cData4 :=
  (.add cData32115 cData32121)

def cData32123 : TypedTerm cData32088 cData4 :=
  (.mul cData32103 cData32097)

def cData32124 : TypedTerm cData32088 cData4 :=
  (.mul cData32104 cData32099)

def cData32125 : TypedTerm cData32088 cData4 :=
  (.neg cData32124)

def cData32126 : TypedTerm cData32088 cData4 :=
  (.add cData32123 cData32125)

def cData32127 : TypedTerm cData32088 cData4 :=
  (.mul cData32126 cData32114)

def cData32128 : TypedTerm cData32088 cData4 :=
  (.add cData32110 cData32111)

def cData32129 : TypedTerm cData32088 cData4 :=
  (.mul cData32128 cData32120)

def cData32130 : TypedTerm cData32088 cData4 :=
  (.add cData32127 cData32129)

def cData32131 : TypedTerm cData32088 cData5 :=
  (.pair cData32122 cData32130)

def cData32132 : TypedTerm cData32088 cData6 :=
  (.app cData32090 cData32131)

def cData32133 : TypedTerm cData32088 cData5 :=
  (.bound .zero)

def cData32134 : TypedTerm cData32088 cData4 :=
  (.fst cData32133)

def cData32135 : TypedTerm cData32088 cData4 :=
  (.mul cData32112 cData32134)

def cData32136 : TypedTerm cData32088 cData4 :=
  (.snd cData32133)

def cData32137 : TypedTerm cData32088 cData4 :=
  (.mul cData32119 cData32136)

def cData32138 : TypedTerm cData32088 cData4 :=
  (.add cData32135 cData32137)

def cData32139 : TypedTerm cData32088 cData4 :=
  (.mul cData32126 cData32134)

def cData32140 : TypedTerm cData32088 cData4 :=
  (.mul cData32128 cData32136)

def cData32141 : TypedTerm cData32088 cData4 :=
  (.add cData32139 cData32140)

def cData32142 : TypedTerm cData32088 cData5 :=
  (.pair cData32138 cData32141)

def cData32143 : TypedTerm cData32088 cData4 :=
  (.app cData32132 cData32142)

def cData32144 : TypedTerm cData31949 cData6 :=
  (.lam cData32143)

def cData32145 : TypedTerm cData31897 cData7 :=
  (.lam cData32144)

def cData32146 : TypedFormula cData31897 :=
  (.eq cData32087 cData32145)

def cData32147 : TypedTerm cData31897 cData12 :=
  (.snd cData32086)

def cData32148 : TypedTerm cData31897 cData7 :=
  (.fst cData32147)

def cData32149 : TypedFormula cData31897 :=
  (.eq cData32148 cData32087)

def cData32150 : TypedTerm cData31897 cData11 :=
  (.snd cData32147)

def cData32151 : TypedTerm cData31897 cData4 :=
  (.fst cData32150)

def cData32152 : TypedFormula cData31897 :=
  (.eq cData32151 cData32083)

def cData32153 : TypedTerm cData31897 cData10 :=
  (.snd cData32150)

def cData32154 : TypedTerm cData31897 cData5 :=
  (.fst cData32153)

def cData32155 : TypedTerm cData31897 cData4 :=
  (.star cData32070)

def cData32156 : TypedTerm cData31897 cData4 :=
  (.mul cData32067 cData32155)

def cData32157 : TypedTerm cData31897 cData4 :=
  (.mul cData32070 cData32068)

def cData32158 : TypedTerm cData31897 cData4 :=
  (.neg cData32157)

def cData32159 : TypedTerm cData31897 cData4 :=
  (.add cData32156 cData32158)

def cData32160 : TypedTerm cData31897 cData4 :=
  (.star cData32074)

def cData32161 : TypedTerm cData31897 cData4 :=
  (.mul cData32072 cData32160)

def cData32162 : TypedTerm cData31897 cData4 :=
  (.mul cData32074 cData32073)

def cData32163 : TypedTerm cData31897 cData4 :=
  (.neg cData32162)

def cData32164 : TypedTerm cData31897 cData4 :=
  (.add cData32161 cData32163)

def cData32165 : TypedTerm cData31897 cData4 :=
  (.add cData32159 cData32164)

def cData32166 : TypedTerm cData31897 cData4 :=
  (.add cData32159 cData32165)

def cData32167 : TypedTerm cData31897 cData4 :=
  (.mul cData32166 cData32067)

def cData32168 : TypedTerm cData31897 cData4 :=
  (.mul cData32067 cData32160)

def cData32169 : TypedTerm cData31897 cData4 :=
  (.mul cData32070 cData32073)

def cData32170 : TypedTerm cData31897 cData4 :=
  (.neg cData32169)

def cData32171 : TypedTerm cData31897 cData4 :=
  (.add cData32168 cData32170)

def cData32172 : TypedTerm cData31897 cData4 :=
  (.mul cData32171 cData32072)

def cData32173 : TypedTerm cData31897 cData4 :=
  (.add cData32167 cData32172)

def cData32174 : TypedTerm cData31897 cData4 :=
  (.mul cData32072 cData32155)

def cData32175 : TypedTerm cData31897 cData4 :=
  (.mul cData32074 cData32068)

def cData32176 : TypedTerm cData31897 cData4 :=
  (.neg cData32175)

def cData32177 : TypedTerm cData31897 cData4 :=
  (.add cData32174 cData32176)

def cData32178 : TypedTerm cData31897 cData4 :=
  (.mul cData32177 cData32067)

def cData32179 : TypedTerm cData31897 cData4 :=
  (.add cData32164 cData32165)

def cData32180 : TypedTerm cData31897 cData4 :=
  (.mul cData32179 cData32072)

def cData32181 : TypedTerm cData31897 cData4 :=
  (.add cData32178 cData32180)

def cData32182 : TypedTerm cData31897 cData5 :=
  (.pair cData32173 cData32181)

def cData32183 : TypedFormula cData31897 :=
  (.eq cData32154 cData32182)

def cData32184 : List Ty :=
  [cData8, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32185 : List Ty :=
  [cData16, cData8, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32186 : TypedTerm cData32185 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData32187 : TypedTerm cData32185 cData11 :=
  (.snd cData32186)

def cData32188 : TypedTerm cData32185 cData10 :=
  (.snd cData32187)

def cData32189 : TypedTerm cData32185 cData9 :=
  (.snd cData32188)

def cData32190 : TypedTerm cData32185 cData8 :=
  (.bound (.succ .zero))

def cData32191 : TypedTerm cData32185 cData6 :=
  (.app cData32189 cData32190)

def cData32192 : List Ty :=
  [cData5, cData16, cData8, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32193 : TypedTerm cData32192 cData16 :=
  (.bound (.succ .zero))

def cData32194 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32195 : TypedTerm cData32194 cData15 :=
  (.bound .zero)

def cData32196 : TypedTerm cData32194 cData4 :=
  (.fst cData32195)

def cData32197 : TypedTerm cData32194 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData32198 : TypedTerm cData32194 cData4 :=
  .one

def cData32199 : TypedTerm cData32194 cData5 :=
  (.bound (.succ .zero))

def cData32200 : TypedTerm cData32194 cData4 :=
  (.fst cData32199)

def cData32201 : TypedTerm cData32194 cData5 :=
  (.snd cData32195)

def cData32202 : TypedTerm cData32194 cData4 :=
  (.fst cData32201)

def cData32203 : TypedTerm cData32194 cData4 :=
  (.star cData32202)

def cData32204 : TypedTerm cData32194 cData4 :=
  (.mul cData32200 cData32203)

def cData32205 : TypedTerm cData32194 cData4 :=
  (.snd cData32199)

def cData32206 : TypedTerm cData32194 cData4 :=
  (.snd cData32201)

def cData32207 : TypedTerm cData32194 cData4 :=
  (.star cData32206)

def cData32208 : TypedTerm cData32194 cData4 :=
  (.mul cData32205 cData32207)

def cData32209 : TypedTerm cData32194 cData4 :=
  (.add cData32204 cData32208)

def cData32210 : TypedTerm cData32194 cData4 :=
  (.add cData32198 cData32209)

def cData32211 : TypedTerm cData32194 cData4 :=
  (.mul cData32210 cData32210)

def cData32212 : TypedTerm cData32194 cData4 :=
  (.mul cData32211 cData32210)

def cData32213 : TypedTerm cData32194 cData4 :=
  (.neg cData32209)

def cData32214 : TypedTerm cData32194 cData4 :=
  (.add cData32198 cData32213)

def cData32215 : TypedTerm cData32194 cData4 :=
  (.mul cData32214 cData32214)

def cData32216 : TypedTerm cData32194 cData4 :=
  (.mul cData32215 cData32214)

def cData32217 : TypedTerm cData32194 cData4 :=
  (.inv cData32216)

def cData32218 : TypedTerm cData32194 cData4 :=
  (.ite cData32197 cData32212 cData32217)

def cData32219 : TypedTerm cData32194 cData4 :=
  (.mul cData32196 cData32218)

def cData32220 : TypedTerm cData32192 cData4 :=
  (.sum cData32193 cData32219)

def cData32221 : TypedTerm cData32185 cData6 :=
  (.lam cData32220)

def cData32222 : TypedFormula cData32185 :=
  (.eq cData32191 cData32221)

def cData32223 : TypedTerm cData32185 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData32224 : TypedTerm cData32185 cData12 :=
  (.snd cData32223)

def cData32225 : TypedTerm cData32185 cData11 :=
  (.snd cData32224)

def cData32226 : TypedTerm cData32185 cData10 :=
  (.snd cData32225)

def cData32227 : TypedTerm cData32185 cData9 :=
  (.snd cData32226)

def cData32228 : TypedTerm cData32185 cData6 :=
  (.app cData32227 cData32190)

def cData32229 : TypedTerm cData32194 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData32230 : TypedTerm cData32194 cData11 :=
  (.snd cData32229)

def cData32231 : TypedTerm cData32194 cData10 :=
  (.snd cData32230)

def cData32232 : TypedTerm cData32194 cData5 :=
  (.fst cData32231)

def cData32233 : TypedTerm cData32194 cData4 :=
  (.fst cData32232)

def cData32234 : TypedTerm cData32194 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData32235 : TypedTerm cData32194 cData4 :=
  (.fst cData32234)

def cData32236 : TypedTerm cData32194 cData4 :=
  (.star cData32235)

def cData32237 : TypedTerm cData32194 cData4 :=
  (.mul cData32233 cData32236)

def cData32238 : TypedTerm cData32194 cData4 :=
  (.star cData32233)

def cData32239 : TypedTerm cData32194 cData4 :=
  (.mul cData32235 cData32238)

def cData32240 : TypedTerm cData32194 cData4 :=
  (.neg cData32239)

def cData32241 : TypedTerm cData32194 cData4 :=
  (.add cData32237 cData32240)

def cData32242 : TypedTerm cData32194 cData4 :=
  (.snd cData32232)

def cData32243 : TypedTerm cData32194 cData4 :=
  (.snd cData32234)

def cData32244 : TypedTerm cData32194 cData4 :=
  (.star cData32243)

def cData32245 : TypedTerm cData32194 cData4 :=
  (.mul cData32242 cData32244)

def cData32246 : TypedTerm cData32194 cData4 :=
  (.star cData32242)

def cData32247 : TypedTerm cData32194 cData4 :=
  (.mul cData32243 cData32246)

def cData32248 : TypedTerm cData32194 cData4 :=
  (.neg cData32247)

def cData32249 : TypedTerm cData32194 cData4 :=
  (.add cData32245 cData32248)

def cData32250 : TypedTerm cData32194 cData4 :=
  (.add cData32241 cData32249)

def cData32251 : TypedTerm cData32194 cData4 :=
  (.add cData32241 cData32250)

def cData32252 : TypedTerm cData32194 cData4 :=
  (.mul cData32251 cData32202)

def cData32253 : TypedTerm cData32194 cData4 :=
  (.mul cData32233 cData32244)

def cData32254 : TypedTerm cData32194 cData4 :=
  (.mul cData32235 cData32246)

def cData32255 : TypedTerm cData32194 cData4 :=
  (.neg cData32254)

def cData32256 : TypedTerm cData32194 cData4 :=
  (.add cData32253 cData32255)

def cData32257 : TypedTerm cData32194 cData4 :=
  (.mul cData32256 cData32206)

def cData32258 : TypedTerm cData32194 cData4 :=
  (.add cData32252 cData32257)

def cData32259 : TypedTerm cData32194 cData4 :=
  (.mul cData32242 cData32236)

def cData32260 : TypedTerm cData32194 cData4 :=
  (.mul cData32243 cData32238)

def cData32261 : TypedTerm cData32194 cData4 :=
  (.neg cData32260)

def cData32262 : TypedTerm cData32194 cData4 :=
  (.add cData32259 cData32261)

def cData32263 : TypedTerm cData32194 cData4 :=
  (.mul cData32262 cData32202)

def cData32264 : TypedTerm cData32194 cData4 :=
  (.add cData32249 cData32250)

def cData32265 : TypedTerm cData32194 cData4 :=
  (.mul cData32264 cData32206)

def cData32266 : TypedTerm cData32194 cData4 :=
  (.add cData32263 cData32265)

def cData32267 : TypedTerm cData32194 cData5 :=
  (.pair cData32258 cData32266)

def cData32268 : TypedTerm cData32194 cData4 :=
  (.fst cData32267)

def cData32269 : TypedTerm cData32194 cData4 :=
  (.star cData32268)

def cData32270 : TypedTerm cData32194 cData4 :=
  (.mul cData32200 cData32269)

def cData32271 : TypedTerm cData32194 cData4 :=
  (.snd cData32267)

def cData32272 : TypedTerm cData32194 cData4 :=
  (.star cData32271)

def cData32273 : TypedTerm cData32194 cData4 :=
  (.mul cData32205 cData32272)

def cData32274 : TypedTerm cData32194 cData4 :=
  (.add cData32270 cData32273)

def cData32275 : TypedTerm cData32194 cData4 :=
  (.add cData32198 cData32274)

def cData32276 : TypedTerm cData32194 cData4 :=
  (.mul cData32275 cData32275)

def cData32277 : TypedTerm cData32194 cData4 :=
  (.mul cData32276 cData32275)

def cData32278 : TypedTerm cData32194 cData4 :=
  (.neg cData32274)

def cData32279 : TypedTerm cData32194 cData4 :=
  (.add cData32198 cData32278)

def cData32280 : TypedTerm cData32194 cData4 :=
  (.mul cData32279 cData32279)

def cData32281 : TypedTerm cData32194 cData4 :=
  (.mul cData32280 cData32279)

def cData32282 : TypedTerm cData32194 cData4 :=
  (.inv cData32281)

def cData32283 : TypedTerm cData32194 cData4 :=
  (.ite cData32197 cData32277 cData32282)

def cData32284 : TypedTerm cData32194 cData4 :=
  (.mul cData32196 cData32283)

def cData32285 : TypedTerm cData32192 cData4 :=
  (.sum cData32193 cData32284)

def cData32286 : TypedTerm cData32185 cData6 :=
  (.lam cData32285)

def cData32287 : TypedFormula cData32185 :=
  (.eq cData32228 cData32286)

def cData32288 : TypedFormula cData32185 :=
  (.imp cData32222 cData32287)

def cData32289 : TypedFormula cData32184 :=
  (.all cData16 cData32288)

def cData32290 : TypedFormula cData31897 :=
  (.all cData8 cData32289)

def cData32291 : TypedFormula cData31897 :=
  (.conj cData32183 cData32290)

def cData32292 : TypedFormula cData31897 :=
  (.conj cData32152 cData32291)

def cData32293 : TypedFormula cData31897 :=
  (.conj cData32149 cData32292)

def cData32294 : TypedFormula cData31897 :=
  (.conj cData32146 cData32293)

def cData32295 : TypedFormula cData31897 :=
  (.conj cData32085 cData32294)

def cData32296 : TypedFormula cData28802 :=
  (.ex cData5 cData32295)

def cData32297 : TypedFormula cData28802 :=
  (.conj cData32062 cData32296)

def cData32298 : TypedFormula cData28802 :=
  (.conj cData32038 cData32297)

def cData32299 : TypedTerm cData28802 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData32300 : TypedTerm cData28802 cData4 :=
  (.fst cData32299)

def cData32301 : TypedTerm cData28802 cData4 :=
  (.mul cData32054 cData32300)

def cData32302 : TypedTerm cData28802 cData4 :=
  (.snd cData32299)

def cData32303 : TypedTerm cData28802 cData4 :=
  (.mul cData32057 cData32302)

def cData32304 : TypedTerm cData28802 cData4 :=
  (.add cData32301 cData32303)

def cData32305 : TypedFormula cData28802 :=
  (.eq cData32304 cData31939)

def cData32306 : TypedTerm cData28802 cData4 :=
  (.mul cData32053 cData32302)

def cData32307 : TypedTerm cData28802 cData4 :=
  (.mul cData32056 cData32300)

def cData32308 : TypedTerm cData28802 cData4 :=
  (.neg cData32307)

def cData32309 : TypedTerm cData28802 cData4 :=
  (.add cData32306 cData32308)

def cData32310 : TypedFormula cData28802 :=
  (.eq cData32309 cData32047)

def cData32311 : TypedFormula cData28802 :=
  (.conj cData32305 cData32310)

def cData32312 : TypedTerm cData31897 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData32313 : TypedFormula cData31897 :=
  (.eq cData32069 cData32312)

def cData32314 : TypedFormula cData31897 :=
  (.imp cData32085 cData32313)

def cData32315 : TypedFormula cData28802 :=
  (.all cData5 cData32314)

def cData32316 : TypedFormula cData28802 :=
  (.conj cData32311 cData32315)

def cData32317 : TypedTerm cData31985 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData32318 : TypedTerm cData31985 cData11 :=
  (.snd cData32317)

def cData32319 : TypedTerm cData31985 cData10 :=
  (.snd cData32318)

def cData32320 : TypedTerm cData31985 cData9 :=
  (.snd cData32319)

def cData32321 : TypedTerm cData31985 cData6 :=
  (.app cData32320 cData31990)

def cData32322 : TypedFormula cData31985 :=
  (.eq cData32321 cData32035)

def cData32323 : TypedFormula cData31984 :=
  (.ex cData16 cData32322)

def cData32324 : TypedFormula cData28802 :=
  (.all cData8 cData32323)

def cData32325 : TypedFormula cData28802 :=
  (.conj cData32324 cData32062)

def cData32326 : List (TypedFormula cData28802) :=
  [cData31927, cData31947, cData31983, cData32024, cData32298, cData32316, cData32325]

def cData32327 : TypedTerm cData28802 cData4 :=
  (.star cData28812)

def cData32328 : TypedTerm cData28802 cData4 :=
  (.mul cData28824 cData32327)

def cData32329 : TypedTerm cData28802 cData4 :=
  (.star cData28817)

def cData32330 : TypedTerm cData28802 cData4 :=
  (.mul cData28827 cData32329)

def cData32331 : TypedTerm cData28802 cData4 :=
  (.add cData32328 cData32330)

def cData32332 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData32331)

def cData32333 : TypedTerm cData28802 cData4 :=
  (.mul cData32332 cData32332)

def cData32334 : TypedTerm cData28802 cData4 :=
  (.mul cData32333 cData32332)

def cData32335 : TypedTerm cData28802 cData4 :=
  (.neg cData32331)

def cData32336 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData32335)

def cData32337 : TypedTerm cData28802 cData4 :=
  (.mul cData32336 cData32336)

def cData32338 : TypedTerm cData28802 cData4 :=
  (.mul cData32337 cData32336)

def cData32339 : TypedTerm cData28802 cData4 :=
  (.inv cData32338)

def cData32340 : TypedTerm cData28802 cData4 :=
  (.ite cData28821 cData32334 cData32339)

def cData32341 : TypedTerm cData28802 cData4 :=
  (.mul cData28804 cData32340)

def cData32342 : TypedTerm cData28802 cData4 :=
  (.mul cData28846 cData28825)

def cData32343 : TypedTerm cData28802 cData4 :=
  (.mul cData28851 cData28828)

def cData32344 : TypedTerm cData28802 cData4 :=
  (.add cData32342 cData32343)

def cData32345 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData32344)

def cData32346 : TypedTerm cData28802 cData4 :=
  (.mul cData32345 cData32345)

def cData32347 : TypedTerm cData28802 cData4 :=
  (.mul cData32346 cData32345)

def cData32348 : TypedTerm cData28802 cData4 :=
  (.neg cData32344)

def cData32349 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData32348)

def cData32350 : TypedTerm cData28802 cData4 :=
  (.mul cData32349 cData32349)

def cData32351 : TypedTerm cData28802 cData4 :=
  (.mul cData32350 cData32349)

def cData32352 : TypedTerm cData28802 cData4 :=
  (.inv cData32351)

def cData32353 : TypedTerm cData28802 cData4 :=
  (.ite cData28821 cData32347 cData32352)

def cData32354 : TypedTerm cData28802 cData4 :=
  (.mul cData28804 cData32353)

def cData32355 : TypedFormula cData28802 :=
  (.eq cData32341 cData32354)

def cData32356 : TypedFormula cData28802 :=
  (.imp cData32355 cData31888)

def cProof380 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.mul (.fst (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))))))))))))

theorem cAccepted380 : checkTyped inferRule cData28802 cData32326 cData32356 cProof380 = true :=
  by decide +kernel

def cData32357 : TypedTerm cData28802 cData4 :=
  (.fst cData28818)

def cData32358 : TypedTerm cData28802 cData4 :=
  (.star cData32357)

def cData32359 : TypedTerm cData28802 cData4 :=
  (.mul cData28824 cData32358)

def cData32360 : TypedTerm cData28802 cData4 :=
  (.snd cData28818)

def cData32361 : TypedTerm cData28802 cData4 :=
  (.star cData32360)

def cData32362 : TypedTerm cData28802 cData4 :=
  (.mul cData28827 cData32361)

def cData32363 : TypedTerm cData28802 cData4 :=
  (.add cData32359 cData32362)

def cData32364 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData32363)

def cData32365 : TypedTerm cData28802 cData4 :=
  (.mul cData32364 cData32364)

def cData32366 : TypedTerm cData28802 cData4 :=
  (.mul cData32365 cData32364)

def cData32367 : TypedTerm cData28802 cData4 :=
  (.neg cData32363)

def cData32368 : TypedTerm cData28802 cData4 :=
  (.add cData28822 cData32367)

def cData32369 : TypedTerm cData28802 cData4 :=
  (.mul cData32368 cData32368)

def cData32370 : TypedTerm cData28802 cData4 :=
  (.mul cData32369 cData32368)

def cData32371 : TypedTerm cData28802 cData4 :=
  (.inv cData32370)

def cData32372 : TypedTerm cData28802 cData4 :=
  (.ite cData28821 cData32366 cData32371)

def cData32373 : TypedTerm cData28802 cData4 :=
  (.mul cData28804 cData32372)

def cData32374 : TypedFormula cData28802 :=
  (.eq cData32373 cData28867)

def cData32375 : TypedFormula cData28802 :=
  (.imp cData32374 cData32355)

def cProof381 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 32 (.eq (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))))))))))))

theorem cAccepted381 : checkTyped inferRule cData28802 cData32326 cData32375 cProof381 = true :=
  by decide +kernel

def cData32376 : TypedFormula cData28802 :=
  (.eq cData32372 cData28866)

def cData32377 : TypedTerm cData31897 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData32378 : TypedTerm cData31897 cData4 :=
  .one

def cData32379 : TypedTerm cData31897 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData32380 : TypedTerm cData31897 cData4 :=
  (.fst cData32379)

def cData32381 : TypedTerm cData31897 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData32382 : TypedTerm cData31897 cData4 :=
  (.mul cData32381 cData32070)

def cData32383 : TypedTerm cData31897 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData32384 : TypedTerm cData31897 cData4 :=
  (.mul cData32383 cData32074)

def cData32385 : TypedTerm cData31897 cData4 :=
  (.add cData32382 cData32384)

def cData32386 : TypedTerm cData31897 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData32387 : TypedTerm cData31897 cData4 :=
  (.mul cData32386 cData32070)

def cData32388 : TypedTerm cData31897 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData32389 : TypedTerm cData31897 cData4 :=
  (.mul cData32388 cData32074)

def cData32390 : TypedTerm cData31897 cData4 :=
  (.add cData32387 cData32389)

def cData32391 : TypedTerm cData31897 cData5 :=
  (.pair cData32385 cData32390)

def cData32392 : TypedTerm cData31897 cData4 :=
  (.fst cData32391)

def cData32393 : TypedTerm cData31897 cData4 :=
  (.star cData32392)

def cData32394 : TypedTerm cData31897 cData4 :=
  (.mul cData32380 cData32393)

def cData32395 : TypedTerm cData31897 cData4 :=
  (.snd cData32379)

def cData32396 : TypedTerm cData31897 cData4 :=
  (.snd cData32391)

def cData32397 : TypedTerm cData31897 cData4 :=
  (.star cData32396)

def cData32398 : TypedTerm cData31897 cData4 :=
  (.mul cData32395 cData32397)

def cData32399 : TypedTerm cData31897 cData4 :=
  (.add cData32394 cData32398)

def cData32400 : TypedTerm cData31897 cData4 :=
  (.add cData32378 cData32399)

def cData32401 : TypedTerm cData31897 cData4 :=
  (.mul cData32400 cData32400)

def cData32402 : TypedTerm cData31897 cData4 :=
  (.mul cData32401 cData32400)

def cData32403 : TypedTerm cData31897 cData4 :=
  (.neg cData32399)

def cData32404 : TypedTerm cData31897 cData4 :=
  (.add cData32378 cData32403)

def cData32405 : TypedTerm cData31897 cData4 :=
  (.mul cData32404 cData32404)

def cData32406 : TypedTerm cData31897 cData4 :=
  (.mul cData32405 cData32404)

def cData32407 : TypedTerm cData31897 cData4 :=
  (.inv cData32406)

def cData32408 : TypedTerm cData31897 cData4 :=
  (.ite cData32377 cData32402 cData32407)

def cData32409 : TypedTerm cData31897 cData4 :=
  (.star cData32381)

def cData32410 : TypedTerm cData31897 cData4 :=
  (.mul cData32409 cData32380)

def cData32411 : TypedTerm cData31897 cData4 :=
  (.star cData32386)

def cData32412 : TypedTerm cData31897 cData4 :=
  (.mul cData32411 cData32395)

def cData32413 : TypedTerm cData31897 cData4 :=
  (.add cData32410 cData32412)

def cData32414 : TypedTerm cData31897 cData4 :=
  (.star cData32383)

def cData32415 : TypedTerm cData31897 cData4 :=
  (.mul cData32414 cData32380)

def cData32416 : TypedTerm cData31897 cData4 :=
  (.star cData32388)

def cData32417 : TypedTerm cData31897 cData4 :=
  (.mul cData32416 cData32395)

def cData32418 : TypedTerm cData31897 cData4 :=
  (.add cData32415 cData32417)

def cData32419 : TypedTerm cData31897 cData5 :=
  (.pair cData32413 cData32418)

def cData32420 : TypedTerm cData31897 cData4 :=
  (.fst cData32419)

def cData32421 : TypedTerm cData31897 cData4 :=
  (.mul cData32420 cData32155)

def cData32422 : TypedTerm cData31897 cData4 :=
  (.snd cData32419)

def cData32423 : TypedTerm cData31897 cData4 :=
  (.mul cData32422 cData32160)

def cData32424 : TypedTerm cData31897 cData4 :=
  (.add cData32421 cData32423)

def cData32425 : TypedTerm cData31897 cData4 :=
  (.add cData32378 cData32424)

def cData32426 : TypedTerm cData31897 cData4 :=
  (.mul cData32425 cData32425)

def cData32427 : TypedTerm cData31897 cData4 :=
  (.mul cData32426 cData32425)

def cData32428 : TypedTerm cData31897 cData4 :=
  (.neg cData32424)

def cData32429 : TypedTerm cData31897 cData4 :=
  (.add cData32378 cData32428)

def cData32430 : TypedTerm cData31897 cData4 :=
  (.mul cData32429 cData32429)

def cData32431 : TypedTerm cData31897 cData4 :=
  (.mul cData32430 cData32429)

def cData32432 : TypedTerm cData31897 cData4 :=
  (.inv cData32431)

def cData32433 : TypedTerm cData31897 cData4 :=
  (.ite cData32377 cData32427 cData32432)

def cData32434 : TypedFormula cData31897 :=
  (.eq cData32408 cData32433)

def cData32435 : TypedFormula cData28802 :=
  (.all cData5 cData32434)

def cData32436 : TypedTerm cData31949 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData32437 : TypedTerm cData31949 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData32438 : TypedTerm cData31949 cData4 :=
  (.mul cData32437 cData31955)

def cData32439 : TypedTerm cData31949 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData32440 : TypedTerm cData31949 cData4 :=
  (.mul cData32439 cData31959)

def cData32441 : TypedTerm cData31949 cData4 :=
  (.add cData32438 cData32440)

def cData32442 : TypedTerm cData31949 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData32443 : TypedTerm cData31949 cData4 :=
  (.mul cData32442 cData31955)

def cData32444 : TypedTerm cData31949 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData32445 : TypedTerm cData31949 cData4 :=
  (.mul cData32444 cData31959)

def cData32446 : TypedTerm cData31949 cData4 :=
  (.add cData32443 cData32445)

def cData32447 : TypedTerm cData31949 cData5 :=
  (.pair cData32441 cData32446)

def cData32448 : TypedTerm cData31949 cData4 :=
  (.fst cData32447)

def cData32449 : TypedTerm cData31949 cData4 :=
  (.star cData32448)

def cData32450 : TypedTerm cData31949 cData4 :=
  (.mul cData31953 cData32449)

def cData32451 : TypedTerm cData31949 cData4 :=
  (.snd cData32447)

def cData32452 : TypedTerm cData31949 cData4 :=
  (.star cData32451)

def cData32453 : TypedTerm cData31949 cData4 :=
  (.mul cData31958 cData32452)

def cData32454 : TypedTerm cData31949 cData4 :=
  (.add cData32450 cData32453)

def cData32455 : TypedTerm cData31949 cData4 :=
  (.add cData31951 cData32454)

def cData32456 : TypedTerm cData31949 cData4 :=
  (.mul cData32455 cData32455)

def cData32457 : TypedTerm cData31949 cData4 :=
  (.mul cData32456 cData32455)

def cData32458 : TypedTerm cData31949 cData4 :=
  (.neg cData32454)

def cData32459 : TypedTerm cData31949 cData4 :=
  (.add cData31951 cData32458)

def cData32460 : TypedTerm cData31949 cData4 :=
  (.mul cData32459 cData32459)

def cData32461 : TypedTerm cData31949 cData4 :=
  (.mul cData32460 cData32459)

def cData32462 : TypedTerm cData31949 cData4 :=
  (.inv cData32461)

def cData32463 : TypedTerm cData31949 cData4 :=
  (.ite cData32436 cData32457 cData32462)

def cData32464 : TypedTerm cData31949 cData4 :=
  (.star cData32437)

def cData32465 : TypedTerm cData31949 cData4 :=
  (.mul cData32464 cData31953)

def cData32466 : TypedTerm cData31949 cData4 :=
  (.star cData32442)

def cData32467 : TypedTerm cData31949 cData4 :=
  (.mul cData32466 cData31958)

def cData32468 : TypedTerm cData31949 cData4 :=
  (.add cData32465 cData32467)

def cData32469 : TypedTerm cData31949 cData4 :=
  (.star cData32439)

def cData32470 : TypedTerm cData31949 cData4 :=
  (.mul cData32469 cData31953)

def cData32471 : TypedTerm cData31949 cData4 :=
  (.star cData32444)

def cData32472 : TypedTerm cData31949 cData4 :=
  (.mul cData32471 cData31958)

def cData32473 : TypedTerm cData31949 cData4 :=
  (.add cData32470 cData32472)

def cData32474 : TypedTerm cData31949 cData5 :=
  (.pair cData32468 cData32473)

def cData32475 : TypedTerm cData31949 cData4 :=
  (.fst cData32474)

def cData32476 : TypedTerm cData31949 cData4 :=
  (.mul cData32475 cData31956)

def cData32477 : TypedTerm cData31949 cData4 :=
  (.snd cData32474)

def cData32478 : TypedTerm cData31949 cData4 :=
  (.mul cData32477 cData31960)

def cData32479 : TypedTerm cData31949 cData4 :=
  (.add cData32476 cData32478)

def cData32480 : TypedTerm cData31949 cData4 :=
  (.add cData31951 cData32479)

def cData32481 : TypedTerm cData31949 cData4 :=
  (.mul cData32480 cData32480)

def cData32482 : TypedTerm cData31949 cData4 :=
  (.mul cData32481 cData32480)

def cData32483 : TypedTerm cData31949 cData4 :=
  (.neg cData32479)

def cData32484 : TypedTerm cData31949 cData4 :=
  (.add cData31951 cData32483)

def cData32485 : TypedTerm cData31949 cData4 :=
  (.mul cData32484 cData32484)

def cData32486 : TypedTerm cData31949 cData4 :=
  (.mul cData32485 cData32484)

def cData32487 : TypedTerm cData31949 cData4 :=
  (.inv cData32486)

def cData32488 : TypedTerm cData31949 cData4 :=
  (.ite cData32436 cData32482 cData32487)

def cData32489 : TypedFormula cData31949 :=
  (.eq cData32463 cData32488)

def cData32490 : TypedFormula cData31897 :=
  (.all cData5 cData32489)

def cData32491 : TypedFormula cData28802 :=
  (.all cData5 cData32490)

def cData32492 : List Ty :=
  [cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32493 : List Ty :=
  [cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32494 : List Ty :=
  [cData5, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32495 : TypedTerm cData32494 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData32496 : TypedTerm cData32494 cData4 :=
  .one

def cData32497 : TypedTerm cData32494 cData5 :=
  (.bound (.succ .zero))

def cData32498 : TypedTerm cData32494 cData4 :=
  (.fst cData32497)

def cData32499 : TypedTerm cData32494 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData32500 : TypedTerm cData32494 cData5 :=
  (.bound .zero)

def cData32501 : TypedTerm cData32494 cData4 :=
  (.fst cData32500)

def cData32502 : TypedTerm cData32494 cData4 :=
  (.mul cData32499 cData32501)

def cData32503 : TypedTerm cData32494 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData32504 : TypedTerm cData32494 cData4 :=
  (.snd cData32500)

def cData32505 : TypedTerm cData32494 cData4 :=
  (.mul cData32503 cData32504)

def cData32506 : TypedTerm cData32494 cData4 :=
  (.add cData32502 cData32505)

def cData32507 : TypedTerm cData32494 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData32508 : TypedTerm cData32494 cData4 :=
  (.mul cData32507 cData32501)

def cData32509 : TypedTerm cData32494 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData32510 : TypedTerm cData32494 cData4 :=
  (.mul cData32509 cData32504)

def cData32511 : TypedTerm cData32494 cData4 :=
  (.add cData32508 cData32510)

def cData32512 : TypedTerm cData32494 cData5 :=
  (.pair cData32506 cData32511)

def cData32513 : TypedTerm cData32494 cData4 :=
  (.fst cData32512)

def cData32514 : TypedTerm cData32494 cData4 :=
  (.star cData32513)

def cData32515 : TypedTerm cData32494 cData4 :=
  (.mul cData32498 cData32514)

def cData32516 : TypedTerm cData32494 cData4 :=
  (.snd cData32497)

def cData32517 : TypedTerm cData32494 cData4 :=
  (.snd cData32512)

def cData32518 : TypedTerm cData32494 cData4 :=
  (.star cData32517)

def cData32519 : TypedTerm cData32494 cData4 :=
  (.mul cData32516 cData32518)

def cData32520 : TypedTerm cData32494 cData4 :=
  (.add cData32515 cData32519)

def cData32521 : TypedTerm cData32494 cData4 :=
  (.add cData32496 cData32520)

def cData32522 : TypedTerm cData32494 cData4 :=
  (.mul cData32521 cData32521)

def cData32523 : TypedTerm cData32494 cData4 :=
  (.mul cData32522 cData32521)

def cData32524 : TypedTerm cData32494 cData4 :=
  (.neg cData32520)

def cData32525 : TypedTerm cData32494 cData4 :=
  (.add cData32496 cData32524)

def cData32526 : TypedTerm cData32494 cData4 :=
  (.mul cData32525 cData32525)

def cData32527 : TypedTerm cData32494 cData4 :=
  (.mul cData32526 cData32525)

def cData32528 : TypedTerm cData32494 cData4 :=
  (.inv cData32527)

def cData32529 : TypedTerm cData32494 cData4 :=
  (.ite cData32495 cData32523 cData32528)

def cData32530 : TypedTerm cData32494 cData4 :=
  (.star cData32499)

def cData32531 : TypedTerm cData32494 cData4 :=
  (.mul cData32530 cData32498)

def cData32532 : TypedTerm cData32494 cData4 :=
  (.star cData32507)

def cData32533 : TypedTerm cData32494 cData4 :=
  (.mul cData32532 cData32516)

def cData32534 : TypedTerm cData32494 cData4 :=
  (.add cData32531 cData32533)

def cData32535 : TypedTerm cData32494 cData4 :=
  (.star cData32503)

def cData32536 : TypedTerm cData32494 cData4 :=
  (.mul cData32535 cData32498)

def cData32537 : TypedTerm cData32494 cData4 :=
  (.star cData32509)

def cData32538 : TypedTerm cData32494 cData4 :=
  (.mul cData32537 cData32516)

def cData32539 : TypedTerm cData32494 cData4 :=
  (.add cData32536 cData32538)

def cData32540 : TypedTerm cData32494 cData5 :=
  (.pair cData32534 cData32539)

def cData32541 : TypedTerm cData32494 cData4 :=
  (.fst cData32540)

def cData32542 : TypedTerm cData32494 cData4 :=
  (.star cData32501)

def cData32543 : TypedTerm cData32494 cData4 :=
  (.mul cData32541 cData32542)

def cData32544 : TypedTerm cData32494 cData4 :=
  (.snd cData32540)

def cData32545 : TypedTerm cData32494 cData4 :=
  (.star cData32504)

def cData32546 : TypedTerm cData32494 cData4 :=
  (.mul cData32544 cData32545)

def cData32547 : TypedTerm cData32494 cData4 :=
  (.add cData32543 cData32546)

def cData32548 : TypedTerm cData32494 cData4 :=
  (.add cData32496 cData32547)

def cData32549 : TypedTerm cData32494 cData4 :=
  (.mul cData32548 cData32548)

def cData32550 : TypedTerm cData32494 cData4 :=
  (.mul cData32549 cData32548)

def cData32551 : TypedTerm cData32494 cData4 :=
  (.neg cData32547)

def cData32552 : TypedTerm cData32494 cData4 :=
  (.add cData32496 cData32551)

def cData32553 : TypedTerm cData32494 cData4 :=
  (.mul cData32552 cData32552)

def cData32554 : TypedTerm cData32494 cData4 :=
  (.mul cData32553 cData32552)

def cData32555 : TypedTerm cData32494 cData4 :=
  (.inv cData32554)

def cData32556 : TypedTerm cData32494 cData4 :=
  (.ite cData32495 cData32550 cData32555)

def cData32557 : TypedFormula cData32494 :=
  (.eq cData32529 cData32556)

def cData32558 : TypedFormula cData32493 :=
  (.all cData5 cData32557)

def cData32559 : TypedFormula cData32492 :=
  (.all cData5 cData32558)

def cData32560 : TypedFormula cData28802 :=
  (.all cData4 cData32559)

def cData32561 : List Ty :=
  [cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32562 : List Ty :=
  [cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32563 : List Ty :=
  [cData5, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32564 : TypedTerm cData32563 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData32565 : TypedTerm cData32563 cData4 :=
  .one

def cData32566 : TypedTerm cData32563 cData5 :=
  (.bound (.succ .zero))

def cData32567 : TypedTerm cData32563 cData4 :=
  (.fst cData32566)

def cData32568 : TypedTerm cData32563 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData32569 : TypedTerm cData32563 cData5 :=
  (.bound .zero)

def cData32570 : TypedTerm cData32563 cData4 :=
  (.fst cData32569)

def cData32571 : TypedTerm cData32563 cData4 :=
  (.mul cData32568 cData32570)

def cData32572 : TypedTerm cData32563 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData32573 : TypedTerm cData32563 cData4 :=
  (.snd cData32569)

def cData32574 : TypedTerm cData32563 cData4 :=
  (.mul cData32572 cData32573)

def cData32575 : TypedTerm cData32563 cData4 :=
  (.add cData32571 cData32574)

def cData32576 : TypedTerm cData32563 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData32577 : TypedTerm cData32563 cData4 :=
  (.mul cData32576 cData32570)

def cData32578 : TypedTerm cData32563 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData32579 : TypedTerm cData32563 cData4 :=
  (.mul cData32578 cData32573)

def cData32580 : TypedTerm cData32563 cData4 :=
  (.add cData32577 cData32579)

def cData32581 : TypedTerm cData32563 cData5 :=
  (.pair cData32575 cData32580)

def cData32582 : TypedTerm cData32563 cData4 :=
  (.fst cData32581)

def cData32583 : TypedTerm cData32563 cData4 :=
  (.star cData32582)

def cData32584 : TypedTerm cData32563 cData4 :=
  (.mul cData32567 cData32583)

def cData32585 : TypedTerm cData32563 cData4 :=
  (.snd cData32566)

def cData32586 : TypedTerm cData32563 cData4 :=
  (.snd cData32581)

def cData32587 : TypedTerm cData32563 cData4 :=
  (.star cData32586)

def cData32588 : TypedTerm cData32563 cData4 :=
  (.mul cData32585 cData32587)

def cData32589 : TypedTerm cData32563 cData4 :=
  (.add cData32584 cData32588)

def cData32590 : TypedTerm cData32563 cData4 :=
  (.add cData32565 cData32589)

def cData32591 : TypedTerm cData32563 cData4 :=
  (.mul cData32590 cData32590)

def cData32592 : TypedTerm cData32563 cData4 :=
  (.mul cData32591 cData32590)

def cData32593 : TypedTerm cData32563 cData4 :=
  (.neg cData32589)

def cData32594 : TypedTerm cData32563 cData4 :=
  (.add cData32565 cData32593)

def cData32595 : TypedTerm cData32563 cData4 :=
  (.mul cData32594 cData32594)

def cData32596 : TypedTerm cData32563 cData4 :=
  (.mul cData32595 cData32594)

def cData32597 : TypedTerm cData32563 cData4 :=
  (.inv cData32596)

def cData32598 : TypedTerm cData32563 cData4 :=
  (.ite cData32564 cData32592 cData32597)

def cData32599 : TypedTerm cData32563 cData4 :=
  (.star cData32568)

def cData32600 : TypedTerm cData32563 cData4 :=
  (.mul cData32599 cData32567)

def cData32601 : TypedTerm cData32563 cData4 :=
  (.star cData32576)

def cData32602 : TypedTerm cData32563 cData4 :=
  (.mul cData32601 cData32585)

def cData32603 : TypedTerm cData32563 cData4 :=
  (.add cData32600 cData32602)

def cData32604 : TypedTerm cData32563 cData4 :=
  (.star cData32572)

def cData32605 : TypedTerm cData32563 cData4 :=
  (.mul cData32604 cData32567)

def cData32606 : TypedTerm cData32563 cData4 :=
  (.star cData32578)

def cData32607 : TypedTerm cData32563 cData4 :=
  (.mul cData32606 cData32585)

def cData32608 : TypedTerm cData32563 cData4 :=
  (.add cData32605 cData32607)

def cData32609 : TypedTerm cData32563 cData5 :=
  (.pair cData32603 cData32608)

def cData32610 : TypedTerm cData32563 cData4 :=
  (.fst cData32609)

def cData32611 : TypedTerm cData32563 cData4 :=
  (.star cData32570)

def cData32612 : TypedTerm cData32563 cData4 :=
  (.mul cData32610 cData32611)

def cData32613 : TypedTerm cData32563 cData4 :=
  (.snd cData32609)

def cData32614 : TypedTerm cData32563 cData4 :=
  (.star cData32573)

def cData32615 : TypedTerm cData32563 cData4 :=
  (.mul cData32613 cData32614)

def cData32616 : TypedTerm cData32563 cData4 :=
  (.add cData32612 cData32615)

def cData32617 : TypedTerm cData32563 cData4 :=
  (.add cData32565 cData32616)

def cData32618 : TypedTerm cData32563 cData4 :=
  (.mul cData32617 cData32617)

def cData32619 : TypedTerm cData32563 cData4 :=
  (.mul cData32618 cData32617)

def cData32620 : TypedTerm cData32563 cData4 :=
  (.neg cData32616)

def cData32621 : TypedTerm cData32563 cData4 :=
  (.add cData32565 cData32620)

def cData32622 : TypedTerm cData32563 cData4 :=
  (.mul cData32621 cData32621)

def cData32623 : TypedTerm cData32563 cData4 :=
  (.mul cData32622 cData32621)

def cData32624 : TypedTerm cData32563 cData4 :=
  (.inv cData32623)

def cData32625 : TypedTerm cData32563 cData4 :=
  (.ite cData32564 cData32619 cData32624)

def cData32626 : TypedFormula cData32563 :=
  (.eq cData32598 cData32625)

def cData32627 : TypedFormula cData32562 :=
  (.all cData5 cData32626)

def cData32628 : TypedFormula cData32561 :=
  (.all cData5 cData32627)

def cData32629 : TypedFormula cData32492 :=
  (.all cData4 cData32628)

def cData32630 : TypedFormula cData28802 :=
  (.all cData4 cData32629)

def cData32631 : List Ty :=
  [cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32632 : List Ty :=
  [cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32633 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32634 : TypedTerm cData32633 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData32635 : TypedTerm cData32633 cData4 :=
  .one

def cData32636 : TypedTerm cData32633 cData5 :=
  (.bound (.succ .zero))

def cData32637 : TypedTerm cData32633 cData4 :=
  (.fst cData32636)

def cData32638 : TypedTerm cData32633 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData32639 : TypedTerm cData32633 cData5 :=
  (.bound .zero)

def cData32640 : TypedTerm cData32633 cData4 :=
  (.fst cData32639)

def cData32641 : TypedTerm cData32633 cData4 :=
  (.mul cData32638 cData32640)

def cData32642 : TypedTerm cData32633 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData32643 : TypedTerm cData32633 cData4 :=
  (.snd cData32639)

def cData32644 : TypedTerm cData32633 cData4 :=
  (.mul cData32642 cData32643)

def cData32645 : TypedTerm cData32633 cData4 :=
  (.add cData32641 cData32644)

def cData32646 : TypedTerm cData32633 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData32647 : TypedTerm cData32633 cData4 :=
  (.mul cData32646 cData32640)

def cData32648 : TypedTerm cData32633 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData32649 : TypedTerm cData32633 cData4 :=
  (.mul cData32648 cData32643)

def cData32650 : TypedTerm cData32633 cData4 :=
  (.add cData32647 cData32649)

def cData32651 : TypedTerm cData32633 cData5 :=
  (.pair cData32645 cData32650)

def cData32652 : TypedTerm cData32633 cData4 :=
  (.fst cData32651)

def cData32653 : TypedTerm cData32633 cData4 :=
  (.star cData32652)

def cData32654 : TypedTerm cData32633 cData4 :=
  (.mul cData32637 cData32653)

def cData32655 : TypedTerm cData32633 cData4 :=
  (.snd cData32636)

def cData32656 : TypedTerm cData32633 cData4 :=
  (.snd cData32651)

def cData32657 : TypedTerm cData32633 cData4 :=
  (.star cData32656)

def cData32658 : TypedTerm cData32633 cData4 :=
  (.mul cData32655 cData32657)

def cData32659 : TypedTerm cData32633 cData4 :=
  (.add cData32654 cData32658)

def cData32660 : TypedTerm cData32633 cData4 :=
  (.add cData32635 cData32659)

def cData32661 : TypedTerm cData32633 cData4 :=
  (.mul cData32660 cData32660)

def cData32662 : TypedTerm cData32633 cData4 :=
  (.mul cData32661 cData32660)

def cData32663 : TypedTerm cData32633 cData4 :=
  (.neg cData32659)

def cData32664 : TypedTerm cData32633 cData4 :=
  (.add cData32635 cData32663)

def cData32665 : TypedTerm cData32633 cData4 :=
  (.mul cData32664 cData32664)

def cData32666 : TypedTerm cData32633 cData4 :=
  (.mul cData32665 cData32664)

def cData32667 : TypedTerm cData32633 cData4 :=
  (.inv cData32666)

def cData32668 : TypedTerm cData32633 cData4 :=
  (.ite cData32634 cData32662 cData32667)

def cData32669 : TypedTerm cData32633 cData4 :=
  (.star cData32638)

def cData32670 : TypedTerm cData32633 cData4 :=
  (.mul cData32669 cData32637)

def cData32671 : TypedTerm cData32633 cData4 :=
  (.star cData32646)

def cData32672 : TypedTerm cData32633 cData4 :=
  (.mul cData32671 cData32655)

def cData32673 : TypedTerm cData32633 cData4 :=
  (.add cData32670 cData32672)

def cData32674 : TypedTerm cData32633 cData4 :=
  (.star cData32642)

def cData32675 : TypedTerm cData32633 cData4 :=
  (.mul cData32674 cData32637)

def cData32676 : TypedTerm cData32633 cData4 :=
  (.star cData32648)

def cData32677 : TypedTerm cData32633 cData4 :=
  (.mul cData32676 cData32655)

def cData32678 : TypedTerm cData32633 cData4 :=
  (.add cData32675 cData32677)

def cData32679 : TypedTerm cData32633 cData5 :=
  (.pair cData32673 cData32678)

def cData32680 : TypedTerm cData32633 cData4 :=
  (.fst cData32679)

def cData32681 : TypedTerm cData32633 cData4 :=
  (.star cData32640)

def cData32682 : TypedTerm cData32633 cData4 :=
  (.mul cData32680 cData32681)

def cData32683 : TypedTerm cData32633 cData4 :=
  (.snd cData32679)

def cData32684 : TypedTerm cData32633 cData4 :=
  (.star cData32643)

def cData32685 : TypedTerm cData32633 cData4 :=
  (.mul cData32683 cData32684)

def cData32686 : TypedTerm cData32633 cData4 :=
  (.add cData32682 cData32685)

def cData32687 : TypedTerm cData32633 cData4 :=
  (.add cData32635 cData32686)

def cData32688 : TypedTerm cData32633 cData4 :=
  (.mul cData32687 cData32687)

def cData32689 : TypedTerm cData32633 cData4 :=
  (.mul cData32688 cData32687)

def cData32690 : TypedTerm cData32633 cData4 :=
  (.neg cData32686)

def cData32691 : TypedTerm cData32633 cData4 :=
  (.add cData32635 cData32690)

def cData32692 : TypedTerm cData32633 cData4 :=
  (.mul cData32691 cData32691)

def cData32693 : TypedTerm cData32633 cData4 :=
  (.mul cData32692 cData32691)

def cData32694 : TypedTerm cData32633 cData4 :=
  (.inv cData32693)

def cData32695 : TypedTerm cData32633 cData4 :=
  (.ite cData32634 cData32689 cData32694)

def cData32696 : TypedFormula cData32633 :=
  (.eq cData32668 cData32695)

def cData32697 : TypedFormula cData32632 :=
  (.all cData5 cData32696)

def cData32698 : TypedFormula cData32631 :=
  (.all cData5 cData32697)

def cData32699 : TypedFormula cData32561 :=
  (.all cData4 cData32698)

def cData32700 : TypedFormula cData32492 :=
  (.all cData4 cData32699)

def cData32701 : TypedFormula cData28802 :=
  (.all cData4 cData32700)

def cData32702 : List Ty :=
  [cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32703 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32704 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32705 : TypedTerm cData32704 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData32706 : TypedTerm cData32704 cData4 :=
  .one

def cData32707 : TypedTerm cData32704 cData5 :=
  (.bound (.succ .zero))

def cData32708 : TypedTerm cData32704 cData4 :=
  (.fst cData32707)

def cData32709 : TypedTerm cData32704 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData32710 : TypedTerm cData32704 cData5 :=
  (.bound .zero)

def cData32711 : TypedTerm cData32704 cData4 :=
  (.fst cData32710)

def cData32712 : TypedTerm cData32704 cData4 :=
  (.mul cData32709 cData32711)

def cData32713 : TypedTerm cData32704 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData32714 : TypedTerm cData32704 cData4 :=
  (.snd cData32710)

def cData32715 : TypedTerm cData32704 cData4 :=
  (.mul cData32713 cData32714)

def cData32716 : TypedTerm cData32704 cData4 :=
  (.add cData32712 cData32715)

def cData32717 : TypedTerm cData32704 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData32718 : TypedTerm cData32704 cData4 :=
  (.mul cData32717 cData32711)

def cData32719 : TypedTerm cData32704 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData32720 : TypedTerm cData32704 cData4 :=
  (.mul cData32719 cData32714)

def cData32721 : TypedTerm cData32704 cData4 :=
  (.add cData32718 cData32720)

def cData32722 : TypedTerm cData32704 cData5 :=
  (.pair cData32716 cData32721)

def cData32723 : TypedTerm cData32704 cData4 :=
  (.fst cData32722)

def cData32724 : TypedTerm cData32704 cData4 :=
  (.star cData32723)

def cData32725 : TypedTerm cData32704 cData4 :=
  (.mul cData32708 cData32724)

def cData32726 : TypedTerm cData32704 cData4 :=
  (.snd cData32707)

def cData32727 : TypedTerm cData32704 cData4 :=
  (.snd cData32722)

def cData32728 : TypedTerm cData32704 cData4 :=
  (.star cData32727)

def cData32729 : TypedTerm cData32704 cData4 :=
  (.mul cData32726 cData32728)

def cData32730 : TypedTerm cData32704 cData4 :=
  (.add cData32725 cData32729)

def cData32731 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData32730)

def cData32732 : TypedTerm cData32704 cData4 :=
  (.mul cData32731 cData32731)

def cData32733 : TypedTerm cData32704 cData4 :=
  (.mul cData32732 cData32731)

def cData32734 : TypedTerm cData32704 cData4 :=
  (.neg cData32730)

def cData32735 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData32734)

def cData32736 : TypedTerm cData32704 cData4 :=
  (.mul cData32735 cData32735)

def cData32737 : TypedTerm cData32704 cData4 :=
  (.mul cData32736 cData32735)

def cData32738 : TypedTerm cData32704 cData4 :=
  (.inv cData32737)

def cData32739 : TypedTerm cData32704 cData4 :=
  (.ite cData32705 cData32733 cData32738)

def cData32740 : TypedTerm cData32704 cData4 :=
  (.star cData32709)

def cData32741 : TypedTerm cData32704 cData4 :=
  (.mul cData32740 cData32708)

def cData32742 : TypedTerm cData32704 cData4 :=
  (.star cData32717)

def cData32743 : TypedTerm cData32704 cData4 :=
  (.mul cData32742 cData32726)

def cData32744 : TypedTerm cData32704 cData4 :=
  (.add cData32741 cData32743)

def cData32745 : TypedTerm cData32704 cData4 :=
  (.star cData32713)

def cData32746 : TypedTerm cData32704 cData4 :=
  (.mul cData32745 cData32708)

def cData32747 : TypedTerm cData32704 cData4 :=
  (.star cData32719)

def cData32748 : TypedTerm cData32704 cData4 :=
  (.mul cData32747 cData32726)

def cData32749 : TypedTerm cData32704 cData4 :=
  (.add cData32746 cData32748)

def cData32750 : TypedTerm cData32704 cData5 :=
  (.pair cData32744 cData32749)

def cData32751 : TypedTerm cData32704 cData4 :=
  (.fst cData32750)

def cData32752 : TypedTerm cData32704 cData4 :=
  (.star cData32711)

def cData32753 : TypedTerm cData32704 cData4 :=
  (.mul cData32751 cData32752)

def cData32754 : TypedTerm cData32704 cData4 :=
  (.snd cData32750)

def cData32755 : TypedTerm cData32704 cData4 :=
  (.star cData32714)

def cData32756 : TypedTerm cData32704 cData4 :=
  (.mul cData32754 cData32755)

def cData32757 : TypedTerm cData32704 cData4 :=
  (.add cData32753 cData32756)

def cData32758 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData32757)

def cData32759 : TypedTerm cData32704 cData4 :=
  (.mul cData32758 cData32758)

def cData32760 : TypedTerm cData32704 cData4 :=
  (.mul cData32759 cData32758)

def cData32761 : TypedTerm cData32704 cData4 :=
  (.neg cData32757)

def cData32762 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData32761)

def cData32763 : TypedTerm cData32704 cData4 :=
  (.mul cData32762 cData32762)

def cData32764 : TypedTerm cData32704 cData4 :=
  (.mul cData32763 cData32762)

def cData32765 : TypedTerm cData32704 cData4 :=
  (.inv cData32764)

def cData32766 : TypedTerm cData32704 cData4 :=
  (.ite cData32705 cData32760 cData32765)

def cData32767 : TypedFormula cData32704 :=
  (.eq cData32739 cData32766)

def cData32768 : TypedFormula cData32703 :=
  (.all cData5 cData32767)

def cData32769 : TypedFormula cData32702 :=
  (.all cData5 cData32768)

def cData32770 : TypedFormula cData32631 :=
  (.all cData4 cData32769)

def cData32771 : TypedFormula cData32561 :=
  (.all cData4 cData32770)

def cData32772 : TypedFormula cData32492 :=
  (.all cData4 cData32771)

def cData32773 : TypedFormula cData28802 :=
  (.all cData4 cData32772)

def cData32774 : List Ty :=
  [cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32775 : List Ty :=
  [cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32776 : List Ty :=
  [cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32777 : List Ty :=
  [cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32778 : List Ty :=
  [cData4, cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32779 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32780 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32781 : TypedTerm cData32780 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData32782 : TypedTerm cData32780 cData4 :=
  .one

def cData32783 : TypedTerm cData32780 cData5 :=
  (.bound (.succ .zero))

def cData32784 : TypedTerm cData32780 cData4 :=
  (.fst cData32783)

def cData32785 : TypedTerm cData32780 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData32786 : TypedTerm cData32780 cData5 :=
  (.bound .zero)

def cData32787 : TypedTerm cData32780 cData4 :=
  (.fst cData32786)

def cData32788 : TypedTerm cData32780 cData4 :=
  (.mul cData32785 cData32787)

def cData32789 : TypedTerm cData32780 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData32790 : TypedTerm cData32780 cData4 :=
  (.snd cData32786)

def cData32791 : TypedTerm cData32780 cData4 :=
  (.mul cData32789 cData32790)

def cData32792 : TypedTerm cData32780 cData4 :=
  (.add cData32788 cData32791)

def cData32793 : TypedTerm cData32780 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData32794 : TypedTerm cData32780 cData4 :=
  (.mul cData32793 cData32787)

def cData32795 : TypedTerm cData32780 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData32796 : TypedTerm cData32780 cData4 :=
  (.mul cData32795 cData32790)

def cData32797 : TypedTerm cData32780 cData4 :=
  (.add cData32794 cData32796)

def cData32798 : TypedTerm cData32780 cData5 :=
  (.pair cData32792 cData32797)

def cData32799 : TypedTerm cData32780 cData4 :=
  (.fst cData32798)

def cData32800 : TypedTerm cData32780 cData4 :=
  (.star cData32799)

def cData32801 : TypedTerm cData32780 cData4 :=
  (.mul cData32784 cData32800)

def cData32802 : TypedTerm cData32780 cData4 :=
  (.snd cData32783)

def cData32803 : TypedTerm cData32780 cData4 :=
  (.snd cData32798)

def cData32804 : TypedTerm cData32780 cData4 :=
  (.star cData32803)

def cData32805 : TypedTerm cData32780 cData4 :=
  (.mul cData32802 cData32804)

def cData32806 : TypedTerm cData32780 cData4 :=
  (.add cData32801 cData32805)

def cData32807 : TypedTerm cData32780 cData4 :=
  (.add cData32782 cData32806)

def cData32808 : TypedTerm cData32780 cData4 :=
  (.mul cData32807 cData32807)

def cData32809 : TypedTerm cData32780 cData4 :=
  (.mul cData32808 cData32807)

def cData32810 : TypedTerm cData32780 cData4 :=
  (.neg cData32806)

def cData32811 : TypedTerm cData32780 cData4 :=
  (.add cData32782 cData32810)

def cData32812 : TypedTerm cData32780 cData4 :=
  (.mul cData32811 cData32811)

def cData32813 : TypedTerm cData32780 cData4 :=
  (.mul cData32812 cData32811)

def cData32814 : TypedTerm cData32780 cData4 :=
  (.inv cData32813)

def cData32815 : TypedTerm cData32780 cData4 :=
  (.ite cData32781 cData32809 cData32814)

def cData32816 : TypedTerm cData32780 cData4 :=
  (.star cData32785)

def cData32817 : TypedTerm cData32780 cData4 :=
  (.mul cData32816 cData32784)

def cData32818 : TypedTerm cData32780 cData4 :=
  (.star cData32793)

def cData32819 : TypedTerm cData32780 cData4 :=
  (.mul cData32818 cData32802)

def cData32820 : TypedTerm cData32780 cData4 :=
  (.add cData32817 cData32819)

def cData32821 : TypedTerm cData32780 cData4 :=
  (.star cData32789)

def cData32822 : TypedTerm cData32780 cData4 :=
  (.mul cData32821 cData32784)

def cData32823 : TypedTerm cData32780 cData4 :=
  (.star cData32795)

def cData32824 : TypedTerm cData32780 cData4 :=
  (.mul cData32823 cData32802)

def cData32825 : TypedTerm cData32780 cData4 :=
  (.add cData32822 cData32824)

def cData32826 : TypedTerm cData32780 cData5 :=
  (.pair cData32820 cData32825)

def cData32827 : TypedTerm cData32780 cData4 :=
  (.fst cData32826)

def cData32828 : TypedTerm cData32780 cData4 :=
  (.star cData32787)

def cData32829 : TypedTerm cData32780 cData4 :=
  (.mul cData32827 cData32828)

def cData32830 : TypedTerm cData32780 cData4 :=
  (.snd cData32826)

def cData32831 : TypedTerm cData32780 cData4 :=
  (.star cData32790)

def cData32832 : TypedTerm cData32780 cData4 :=
  (.mul cData32830 cData32831)

def cData32833 : TypedTerm cData32780 cData4 :=
  (.add cData32829 cData32832)

def cData32834 : TypedTerm cData32780 cData4 :=
  (.add cData32782 cData32833)

def cData32835 : TypedTerm cData32780 cData4 :=
  (.mul cData32834 cData32834)

def cData32836 : TypedTerm cData32780 cData4 :=
  (.mul cData32835 cData32834)

def cData32837 : TypedTerm cData32780 cData4 :=
  (.neg cData32833)

def cData32838 : TypedTerm cData32780 cData4 :=
  (.add cData32782 cData32837)

def cData32839 : TypedTerm cData32780 cData4 :=
  (.mul cData32838 cData32838)

def cData32840 : TypedTerm cData32780 cData4 :=
  (.mul cData32839 cData32838)

def cData32841 : TypedTerm cData32780 cData4 :=
  (.inv cData32840)

def cData32842 : TypedTerm cData32780 cData4 :=
  (.ite cData32781 cData32836 cData32841)

def cData32843 : TypedFormula cData32780 :=
  (.eq cData32815 cData32842)

def cData32844 : TypedFormula cData32779 :=
  (.all cData5 cData32843)

def cData32845 : TypedFormula cData32778 :=
  (.all cData5 cData32844)

def cData32846 : TypedFormula cData32777 :=
  (.all cData4 cData32845)

def cData32847 : TypedFormula cData32776 :=
  (.all cData4 cData32846)

def cData32848 : TypedFormula cData32775 :=
  (.all cData4 cData32847)

def cData32849 : TypedFormula cData32774 :=
  (.all cData4 cData32848)

def cData32850 : TypedFormula cData28802 :=
  (.all cData2 cData32849)

def cData32851 : TypedTerm cData32704 cData2 :=
  (.boolean false)

def cData32852 : TypedTerm cData32704 cData4 :=
  (.ite cData32851 cData32733 cData32738)

def cData32853 : TypedTerm cData32704 cData4 :=
  (.ite cData32851 cData32760 cData32765)

def cData32854 : TypedFormula cData32704 :=
  (.eq cData32852 cData32853)

def cData32855 : TypedFormula cData32703 :=
  (.all cData5 cData32854)

def cData32856 : TypedFormula cData32702 :=
  (.all cData5 cData32855)

def cData32857 : TypedFormula cData32631 :=
  (.all cData4 cData32856)

def cData32858 : TypedFormula cData32561 :=
  (.all cData4 cData32857)

def cData32859 : TypedFormula cData32492 :=
  (.all cData4 cData32858)

def cData32860 : TypedFormula cData28802 :=
  (.all cData4 cData32859)

def cData32861 : TypedFormula cData28802 :=
  (.imp cData32860 cData32850)

def cData32862 : TypedTerm cData32704 cData2 :=
  (.boolean true)

def cData32863 : TypedTerm cData32704 cData4 :=
  (.ite cData32862 cData32733 cData32738)

def cData32864 : TypedTerm cData32704 cData4 :=
  (.ite cData32862 cData32760 cData32765)

def cData32865 : TypedFormula cData32704 :=
  (.eq cData32863 cData32864)

def cData32866 : TypedFormula cData32703 :=
  (.all cData5 cData32865)

def cData32867 : TypedFormula cData32702 :=
  (.all cData5 cData32866)

def cData32868 : TypedFormula cData32631 :=
  (.all cData4 cData32867)

def cData32869 : TypedFormula cData32561 :=
  (.all cData4 cData32868)

def cData32870 : TypedFormula cData32492 :=
  (.all cData4 cData32869)

def cData32871 : TypedFormula cData28802 :=
  (.all cData4 cData32870)

def cData32872 : TypedFormula cData28802 :=
  (.imp cData32871 cData32861)

def cProof382 : P :=
  (.rule (.inl (.inr (.inr (.booleanCases (.all .scalar (.all .scalar (.all .scalar (.all .scalar (.all (.prod .scalar .scalar) (.all (.prod .scalar .scalar) (.eq (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))))))))

theorem cAccepted382 : checkTyped inferRule cData28802 cData32326 cData32872 cProof382 = true :=
  by decide +kernel

def cData32873 : TypedTerm cData32492 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData32874 : TypedTerm cData32492 cData11 :=
  (.snd cData32873)

def cData32875 : TypedTerm cData32492 cData10 :=
  (.snd cData32874)

def cData32876 : TypedTerm cData32492 cData9 :=
  (.snd cData32875)

def cData32877 : TypedTerm cData32492 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData32878 : TypedTerm cData32492 cData6 :=
  (.app cData32876 cData32877)

def cData32879 : TypedTerm cData32493 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData32880 : List Ty :=
  [cData15, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32881 : TypedTerm cData32880 cData15 :=
  (.bound .zero)

def cData32882 : TypedTerm cData32880 cData4 :=
  (.fst cData32881)

def cData32883 : TypedTerm cData32880 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData32884 : TypedTerm cData32880 cData4 :=
  .one

def cData32885 : TypedTerm cData32880 cData5 :=
  (.bound (.succ .zero))

def cData32886 : TypedTerm cData32880 cData4 :=
  (.fst cData32885)

def cData32887 : TypedTerm cData32880 cData5 :=
  (.snd cData32881)

def cData32888 : TypedTerm cData32880 cData4 :=
  (.fst cData32887)

def cData32889 : TypedTerm cData32880 cData4 :=
  (.star cData32888)

def cData32890 : TypedTerm cData32880 cData4 :=
  (.mul cData32886 cData32889)

def cData32891 : TypedTerm cData32880 cData4 :=
  (.snd cData32885)

def cData32892 : TypedTerm cData32880 cData4 :=
  (.snd cData32887)

def cData32893 : TypedTerm cData32880 cData4 :=
  (.star cData32892)

def cData32894 : TypedTerm cData32880 cData4 :=
  (.mul cData32891 cData32893)

def cData32895 : TypedTerm cData32880 cData4 :=
  (.add cData32890 cData32894)

def cData32896 : TypedTerm cData32880 cData4 :=
  (.add cData32884 cData32895)

def cData32897 : TypedTerm cData32880 cData4 :=
  (.mul cData32896 cData32896)

def cData32898 : TypedTerm cData32880 cData4 :=
  (.mul cData32897 cData32896)

def cData32899 : TypedTerm cData32880 cData4 :=
  (.neg cData32895)

def cData32900 : TypedTerm cData32880 cData4 :=
  (.add cData32884 cData32899)

def cData32901 : TypedTerm cData32880 cData4 :=
  (.mul cData32900 cData32900)

def cData32902 : TypedTerm cData32880 cData4 :=
  (.mul cData32901 cData32900)

def cData32903 : TypedTerm cData32880 cData4 :=
  (.inv cData32902)

def cData32904 : TypedTerm cData32880 cData4 :=
  (.ite cData32883 cData32898 cData32903)

def cData32905 : TypedTerm cData32880 cData4 :=
  (.mul cData32882 cData32904)

def cData32906 : TypedTerm cData32493 cData4 :=
  (.sum cData32879 cData32905)

def cData32907 : TypedTerm cData32492 cData6 :=
  (.lam cData32906)

def cData32908 : TypedFormula cData32492 :=
  (.eq cData32878 cData32907)

def cData32909 : TypedTerm cData32492 cData5 :=
  (.fst cData32875)

def cData32910 : TypedTerm cData32492 cData4 :=
  (.fst cData32909)

def cData32911 : TypedTerm cData32492 cData4 :=
  (.star cData32910)

def cData32912 : TypedTerm cData32492 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData32913 : TypedTerm cData32492 cData4 :=
  (.fst cData32912)

def cData32914 : TypedTerm cData32492 cData4 :=
  (.mul cData32911 cData32913)

def cData32915 : TypedTerm cData32492 cData4 :=
  (.snd cData32909)

def cData32916 : TypedTerm cData32492 cData4 :=
  (.star cData32915)

def cData32917 : TypedTerm cData32492 cData4 :=
  (.snd cData32912)

def cData32918 : TypedTerm cData32492 cData4 :=
  (.mul cData32916 cData32917)

def cData32919 : TypedTerm cData32492 cData4 :=
  (.add cData32914 cData32918)

def cData32920 : TypedTerm cData32492 cData4 :=
  .zero

def cData32921 : TypedFormula cData32492 :=
  (.eq cData32919 cData32920)

def cData32922 : TypedTerm cData32492 cData4 :=
  (.mul cData32910 cData32917)

def cData32923 : TypedTerm cData32492 cData4 :=
  (.mul cData32915 cData32913)

def cData32924 : TypedTerm cData32492 cData4 :=
  (.neg cData32923)

def cData32925 : TypedTerm cData32492 cData4 :=
  (.add cData32922 cData32924)

def cData32926 : TypedTerm cData32492 cData4 :=
  (.fst cData32874)

def cData32927 : TypedFormula cData32492 :=
  (.eq cData32925 cData32926)

def cData32928 : TypedFormula cData32492 :=
  (.conj cData32921 cData32927)

def cData32929 : TypedTerm cData32492 cData7 :=
  (.fst cData32873)

def cData32930 : TypedTerm cData32494 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData32931 : TypedTerm cData32494 cData4 :=
  (.mul cData32498 cData32542)

def cData32932 : TypedTerm cData32494 cData4 :=
  (.mul cData32516 cData32545)

def cData32933 : TypedTerm cData32494 cData4 :=
  (.add cData32931 cData32932)

def cData32934 : TypedTerm cData32494 cData4 :=
  (.add cData32496 cData32933)

def cData32935 : TypedTerm cData32494 cData4 :=
  (.mul cData32934 cData32934)

def cData32936 : TypedTerm cData32494 cData4 :=
  (.mul cData32935 cData32934)

def cData32937 : TypedTerm cData32494 cData4 :=
  (.neg cData32933)

def cData32938 : TypedTerm cData32494 cData4 :=
  (.add cData32496 cData32937)

def cData32939 : TypedTerm cData32494 cData4 :=
  (.mul cData32938 cData32938)

def cData32940 : TypedTerm cData32494 cData4 :=
  (.mul cData32939 cData32938)

def cData32941 : TypedTerm cData32494 cData4 :=
  (.inv cData32940)

def cData32942 : TypedTerm cData32494 cData4 :=
  (.ite cData32930 cData32936 cData32941)

def cData32943 : TypedTerm cData32493 cData6 :=
  (.lam cData32942)

def cData32944 : TypedTerm cData32492 cData7 :=
  (.lam cData32943)

def cData32945 : TypedFormula cData32492 :=
  (.eq cData32929 cData32944)

def cData32946 : TypedTerm cData32492 cData4 :=
  (.star cData32926)

def cData32947 : TypedTerm cData32492 cData4 :=
  (.mul cData32946 cData32926)

def cData32948 : TypedTerm cData32492 cData4 :=
  .one

def cData32949 : TypedFormula cData32492 :=
  (.eq cData32947 cData32948)

def cData32950 : TypedTerm cData32492 cData4 :=
  (.mul cData32911 cData32910)

def cData32951 : TypedTerm cData32492 cData4 :=
  (.mul cData32916 cData32915)

def cData32952 : TypedTerm cData32492 cData4 :=
  (.add cData32950 cData32951)

def cData32953 : TypedFormula cData32492 :=
  (.eq cData32952 cData32948)

def cData32954 : TypedFormula cData32492 :=
  (.conj cData32949 cData32953)

def cData32955 : TypedFormula cData32492 :=
  (.conj cData32945 cData32954)

def cData32956 : List Ty :=
  [cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32957 : List Ty :=
  [cData16, cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32958 : TypedTerm cData32957 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData32959 : TypedTerm cData32957 cData11 :=
  (.snd cData32958)

def cData32960 : TypedTerm cData32957 cData10 :=
  (.snd cData32959)

def cData32961 : TypedTerm cData32957 cData9 :=
  (.snd cData32960)

def cData32962 : TypedTerm cData32957 cData8 :=
  (.bound (.succ .zero))

def cData32963 : TypedTerm cData32957 cData6 :=
  (.app cData32961 cData32962)

def cData32964 : List Ty :=
  [cData5, cData16, cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32965 : TypedTerm cData32964 cData16 :=
  (.bound (.succ .zero))

def cData32966 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData32967 : TypedTerm cData32966 cData15 :=
  (.bound .zero)

def cData32968 : TypedTerm cData32966 cData4 :=
  (.fst cData32967)

def cData32969 : TypedTerm cData32966 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData32970 : TypedTerm cData32966 cData4 :=
  .one

def cData32971 : TypedTerm cData32966 cData5 :=
  (.bound (.succ .zero))

def cData32972 : TypedTerm cData32966 cData4 :=
  (.fst cData32971)

def cData32973 : TypedTerm cData32966 cData5 :=
  (.snd cData32967)

def cData32974 : TypedTerm cData32966 cData4 :=
  (.fst cData32973)

def cData32975 : TypedTerm cData32966 cData4 :=
  (.star cData32974)

def cData32976 : TypedTerm cData32966 cData4 :=
  (.mul cData32972 cData32975)

def cData32977 : TypedTerm cData32966 cData4 :=
  (.snd cData32971)

def cData32978 : TypedTerm cData32966 cData4 :=
  (.snd cData32973)

def cData32979 : TypedTerm cData32966 cData4 :=
  (.star cData32978)

def cData32980 : TypedTerm cData32966 cData4 :=
  (.mul cData32977 cData32979)

def cData32981 : TypedTerm cData32966 cData4 :=
  (.add cData32976 cData32980)

def cData32982 : TypedTerm cData32966 cData4 :=
  (.add cData32970 cData32981)

def cData32983 : TypedTerm cData32966 cData4 :=
  (.mul cData32982 cData32982)

def cData32984 : TypedTerm cData32966 cData4 :=
  (.mul cData32983 cData32982)

def cData32985 : TypedTerm cData32966 cData4 :=
  (.neg cData32981)

def cData32986 : TypedTerm cData32966 cData4 :=
  (.add cData32970 cData32985)

def cData32987 : TypedTerm cData32966 cData4 :=
  (.mul cData32986 cData32986)

def cData32988 : TypedTerm cData32966 cData4 :=
  (.mul cData32987 cData32986)

def cData32989 : TypedTerm cData32966 cData4 :=
  (.inv cData32988)

def cData32990 : TypedTerm cData32966 cData4 :=
  (.ite cData32969 cData32984 cData32989)

def cData32991 : TypedTerm cData32966 cData4 :=
  (.mul cData32968 cData32990)

def cData32992 : TypedTerm cData32964 cData4 :=
  (.sum cData32965 cData32991)

def cData32993 : TypedTerm cData32957 cData6 :=
  (.lam cData32992)

def cData32994 : TypedFormula cData32957 :=
  (.eq cData32963 cData32993)

def cData32995 : TypedFormula cData32956 :=
  (.ex cData16 cData32994)

def cData32996 : TypedFormula cData32492 :=
  (.all cData8 cData32995)

def cData32997 : TypedTerm cData32957 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData32998 : TypedTerm cData32957 cData12 :=
  (.snd cData32997)

def cData32999 : TypedTerm cData32957 cData11 :=
  (.snd cData32998)

def cData33000 : TypedTerm cData32957 cData10 :=
  (.snd cData32999)

def cData33001 : TypedTerm cData32957 cData9 :=
  (.snd cData33000)

def cData33002 : TypedTerm cData32957 cData6 :=
  (.app cData33001 cData32962)

def cData33003 : TypedTerm cData32966 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData33004 : TypedTerm cData32966 cData4 :=
  (.ite cData33003 cData32984 cData32989)

def cData33005 : TypedTerm cData32966 cData4 :=
  (.mul cData32968 cData33004)

def cData33006 : TypedTerm cData32964 cData4 :=
  (.sum cData32965 cData33005)

def cData33007 : TypedTerm cData32957 cData6 :=
  (.lam cData33006)

def cData33008 : TypedFormula cData32957 :=
  (.eq cData33002 cData33007)

def cData33009 : TypedFormula cData32956 :=
  (.ex cData16 cData33008)

def cData33010 : TypedFormula cData32492 :=
  (.all cData8 cData33009)

def cData33011 : TypedTerm cData32492 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33012 : TypedTerm cData32492 cData7 :=
  (.fst cData33011)

def cData33013 : TypedTerm cData32494 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData33014 : TypedTerm cData32494 cData4 :=
  (.ite cData33013 cData32936 cData32941)

def cData33015 : TypedTerm cData32493 cData6 :=
  (.lam cData33014)

def cData33016 : TypedTerm cData32492 cData7 :=
  (.lam cData33015)

def cData33017 : TypedFormula cData32492 :=
  (.eq cData33012 cData33016)

def cData33018 : TypedTerm cData32492 cData11 :=
  (.snd cData33011)

def cData33019 : TypedTerm cData32492 cData4 :=
  (.fst cData33018)

def cData33020 : TypedTerm cData32492 cData4 :=
  (.star cData33019)

def cData33021 : TypedTerm cData32492 cData4 :=
  (.mul cData33020 cData33019)

def cData33022 : TypedFormula cData32492 :=
  (.eq cData33021 cData32948)

def cData33023 : TypedTerm cData32492 cData10 :=
  (.snd cData33018)

def cData33024 : TypedTerm cData32492 cData5 :=
  (.fst cData33023)

def cData33025 : TypedTerm cData32492 cData4 :=
  (.fst cData33024)

def cData33026 : TypedTerm cData32492 cData4 :=
  (.star cData33025)

def cData33027 : TypedTerm cData32492 cData4 :=
  (.mul cData33026 cData33025)

def cData33028 : TypedTerm cData32492 cData4 :=
  (.snd cData33024)

def cData33029 : TypedTerm cData32492 cData4 :=
  (.star cData33028)

def cData33030 : TypedTerm cData32492 cData4 :=
  (.mul cData33029 cData33028)

def cData33031 : TypedTerm cData32492 cData4 :=
  (.add cData33027 cData33030)

def cData33032 : TypedFormula cData32492 :=
  (.eq cData33031 cData32948)

def cData33033 : TypedFormula cData32492 :=
  (.conj cData33022 cData33032)

def cData33034 : TypedFormula cData32492 :=
  (.conj cData33017 cData33033)

def cData33035 : TypedTerm cData32493 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33036 : TypedTerm cData32493 cData11 :=
  (.snd cData33035)

def cData33037 : TypedTerm cData32493 cData10 :=
  (.snd cData33036)

def cData33038 : TypedTerm cData32493 cData5 :=
  (.fst cData33037)

def cData33039 : TypedTerm cData32493 cData4 :=
  (.fst cData33038)

def cData33040 : TypedTerm cData32493 cData4 :=
  (.star cData33039)

def cData33041 : TypedTerm cData32493 cData5 :=
  (.bound .zero)

def cData33042 : TypedTerm cData32493 cData4 :=
  (.fst cData33041)

def cData33043 : TypedTerm cData32493 cData4 :=
  (.mul cData33040 cData33042)

def cData33044 : TypedTerm cData32493 cData4 :=
  (.snd cData33038)

def cData33045 : TypedTerm cData32493 cData4 :=
  (.star cData33044)

def cData33046 : TypedTerm cData32493 cData4 :=
  (.snd cData33041)

def cData33047 : TypedTerm cData32493 cData4 :=
  (.mul cData33045 cData33046)

def cData33048 : TypedTerm cData32493 cData4 :=
  (.add cData33043 cData33047)

def cData33049 : TypedTerm cData32493 cData4 :=
  .zero

def cData33050 : TypedFormula cData32493 :=
  (.eq cData33048 cData33049)

def cData33051 : TypedTerm cData32493 cData4 :=
  (.mul cData33039 cData33046)

def cData33052 : TypedTerm cData32493 cData4 :=
  (.mul cData33044 cData33042)

def cData33053 : TypedTerm cData32493 cData4 :=
  (.neg cData33052)

def cData33054 : TypedTerm cData32493 cData4 :=
  (.add cData33051 cData33053)

def cData33055 : TypedTerm cData32493 cData4 :=
  (.fst cData33036)

def cData33056 : TypedFormula cData32493 :=
  (.eq cData33054 cData33055)

def cData33057 : TypedFormula cData32493 :=
  (.conj cData33050 cData33056)

def cData33058 : TypedTerm cData32493 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData33059 : TypedTerm cData32493 cData7 :=
  (.fst cData33058)

def cData33060 : List Ty :=
  [cData5, cData5, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33061 : TypedTerm cData33060 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData33062 : TypedTerm cData33060 cData7 :=
  (.fst cData33061)

def cData33063 : TypedTerm cData33060 cData11 :=
  (.snd cData33061)

def cData33064 : TypedTerm cData33060 cData10 :=
  (.snd cData33063)

def cData33065 : TypedTerm cData33060 cData5 :=
  (.fst cData33064)

def cData33066 : TypedTerm cData33060 cData4 :=
  (.fst cData33065)

def cData33067 : TypedTerm cData33060 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData33068 : TypedTerm cData33060 cData4 :=
  (.fst cData33067)

def cData33069 : TypedTerm cData33060 cData4 :=
  (.star cData33068)

def cData33070 : TypedTerm cData33060 cData4 :=
  (.mul cData33066 cData33069)

def cData33071 : TypedTerm cData33060 cData4 :=
  (.star cData33066)

def cData33072 : TypedTerm cData33060 cData4 :=
  (.mul cData33068 cData33071)

def cData33073 : TypedTerm cData33060 cData4 :=
  (.neg cData33072)

def cData33074 : TypedTerm cData33060 cData4 :=
  (.add cData33070 cData33073)

def cData33075 : TypedTerm cData33060 cData4 :=
  (.snd cData33065)

def cData33076 : TypedTerm cData33060 cData4 :=
  (.snd cData33067)

def cData33077 : TypedTerm cData33060 cData4 :=
  (.star cData33076)

def cData33078 : TypedTerm cData33060 cData4 :=
  (.mul cData33075 cData33077)

def cData33079 : TypedTerm cData33060 cData4 :=
  (.star cData33075)

def cData33080 : TypedTerm cData33060 cData4 :=
  (.mul cData33076 cData33079)

def cData33081 : TypedTerm cData33060 cData4 :=
  (.neg cData33080)

def cData33082 : TypedTerm cData33060 cData4 :=
  (.add cData33078 cData33081)

def cData33083 : TypedTerm cData33060 cData4 :=
  (.add cData33074 cData33082)

def cData33084 : TypedTerm cData33060 cData4 :=
  (.add cData33074 cData33083)

def cData33085 : TypedTerm cData33060 cData5 :=
  (.bound (.succ .zero))

def cData33086 : TypedTerm cData33060 cData4 :=
  (.fst cData33085)

def cData33087 : TypedTerm cData33060 cData4 :=
  (.mul cData33084 cData33086)

def cData33088 : TypedTerm cData33060 cData4 :=
  (.mul cData33066 cData33077)

def cData33089 : TypedTerm cData33060 cData4 :=
  (.mul cData33068 cData33079)

def cData33090 : TypedTerm cData33060 cData4 :=
  (.neg cData33089)

def cData33091 : TypedTerm cData33060 cData4 :=
  (.add cData33088 cData33090)

def cData33092 : TypedTerm cData33060 cData4 :=
  (.snd cData33085)

def cData33093 : TypedTerm cData33060 cData4 :=
  (.mul cData33091 cData33092)

def cData33094 : TypedTerm cData33060 cData4 :=
  (.add cData33087 cData33093)

def cData33095 : TypedTerm cData33060 cData4 :=
  (.mul cData33075 cData33069)

def cData33096 : TypedTerm cData33060 cData4 :=
  (.mul cData33076 cData33071)

def cData33097 : TypedTerm cData33060 cData4 :=
  (.neg cData33096)

def cData33098 : TypedTerm cData33060 cData4 :=
  (.add cData33095 cData33097)

def cData33099 : TypedTerm cData33060 cData4 :=
  (.mul cData33098 cData33086)

def cData33100 : TypedTerm cData33060 cData4 :=
  (.add cData33082 cData33083)

def cData33101 : TypedTerm cData33060 cData4 :=
  (.mul cData33100 cData33092)

def cData33102 : TypedTerm cData33060 cData4 :=
  (.add cData33099 cData33101)

def cData33103 : TypedTerm cData33060 cData5 :=
  (.pair cData33094 cData33102)

def cData33104 : TypedTerm cData33060 cData6 :=
  (.app cData33062 cData33103)

def cData33105 : TypedTerm cData33060 cData5 :=
  (.bound .zero)

def cData33106 : TypedTerm cData33060 cData4 :=
  (.fst cData33105)

def cData33107 : TypedTerm cData33060 cData4 :=
  (.mul cData33084 cData33106)

def cData33108 : TypedTerm cData33060 cData4 :=
  (.snd cData33105)

def cData33109 : TypedTerm cData33060 cData4 :=
  (.mul cData33091 cData33108)

def cData33110 : TypedTerm cData33060 cData4 :=
  (.add cData33107 cData33109)

def cData33111 : TypedTerm cData33060 cData4 :=
  (.mul cData33098 cData33106)

def cData33112 : TypedTerm cData33060 cData4 :=
  (.mul cData33100 cData33108)

def cData33113 : TypedTerm cData33060 cData4 :=
  (.add cData33111 cData33112)

def cData33114 : TypedTerm cData33060 cData5 :=
  (.pair cData33110 cData33113)

def cData33115 : TypedTerm cData33060 cData4 :=
  (.app cData33104 cData33114)

def cData33116 : TypedTerm cData32494 cData6 :=
  (.lam cData33115)

def cData33117 : TypedTerm cData32493 cData7 :=
  (.lam cData33116)

def cData33118 : TypedFormula cData32493 :=
  (.eq cData33059 cData33117)

def cData33119 : TypedTerm cData32493 cData12 :=
  (.snd cData33058)

def cData33120 : TypedTerm cData32493 cData7 :=
  (.fst cData33119)

def cData33121 : TypedFormula cData32493 :=
  (.eq cData33120 cData33059)

def cData33122 : TypedTerm cData32493 cData11 :=
  (.snd cData33119)

def cData33123 : TypedTerm cData32493 cData4 :=
  (.fst cData33122)

def cData33124 : TypedFormula cData32493 :=
  (.eq cData33123 cData33055)

def cData33125 : TypedTerm cData32493 cData10 :=
  (.snd cData33122)

def cData33126 : TypedTerm cData32493 cData5 :=
  (.fst cData33125)

def cData33127 : TypedTerm cData32493 cData4 :=
  (.star cData33042)

def cData33128 : TypedTerm cData32493 cData4 :=
  (.mul cData33039 cData33127)

def cData33129 : TypedTerm cData32493 cData4 :=
  (.mul cData33042 cData33040)

def cData33130 : TypedTerm cData32493 cData4 :=
  (.neg cData33129)

def cData33131 : TypedTerm cData32493 cData4 :=
  (.add cData33128 cData33130)

def cData33132 : TypedTerm cData32493 cData4 :=
  (.star cData33046)

def cData33133 : TypedTerm cData32493 cData4 :=
  (.mul cData33044 cData33132)

def cData33134 : TypedTerm cData32493 cData4 :=
  (.mul cData33046 cData33045)

def cData33135 : TypedTerm cData32493 cData4 :=
  (.neg cData33134)

def cData33136 : TypedTerm cData32493 cData4 :=
  (.add cData33133 cData33135)

def cData33137 : TypedTerm cData32493 cData4 :=
  (.add cData33131 cData33136)

def cData33138 : TypedTerm cData32493 cData4 :=
  (.add cData33131 cData33137)

def cData33139 : TypedTerm cData32493 cData4 :=
  (.mul cData33138 cData33039)

def cData33140 : TypedTerm cData32493 cData4 :=
  (.mul cData33039 cData33132)

def cData33141 : TypedTerm cData32493 cData4 :=
  (.mul cData33042 cData33045)

def cData33142 : TypedTerm cData32493 cData4 :=
  (.neg cData33141)

def cData33143 : TypedTerm cData32493 cData4 :=
  (.add cData33140 cData33142)

def cData33144 : TypedTerm cData32493 cData4 :=
  (.mul cData33143 cData33044)

def cData33145 : TypedTerm cData32493 cData4 :=
  (.add cData33139 cData33144)

def cData33146 : TypedTerm cData32493 cData4 :=
  (.mul cData33044 cData33127)

def cData33147 : TypedTerm cData32493 cData4 :=
  (.mul cData33046 cData33040)

def cData33148 : TypedTerm cData32493 cData4 :=
  (.neg cData33147)

def cData33149 : TypedTerm cData32493 cData4 :=
  (.add cData33146 cData33148)

def cData33150 : TypedTerm cData32493 cData4 :=
  (.mul cData33149 cData33039)

def cData33151 : TypedTerm cData32493 cData4 :=
  (.add cData33136 cData33137)

def cData33152 : TypedTerm cData32493 cData4 :=
  (.mul cData33151 cData33044)

def cData33153 : TypedTerm cData32493 cData4 :=
  (.add cData33150 cData33152)

def cData33154 : TypedTerm cData32493 cData5 :=
  (.pair cData33145 cData33153)

def cData33155 : TypedFormula cData32493 :=
  (.eq cData33126 cData33154)

def cData33156 : List Ty :=
  [cData8, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33157 : List Ty :=
  [cData16, cData8, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33158 : TypedTerm cData33157 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData33159 : TypedTerm cData33157 cData11 :=
  (.snd cData33158)

def cData33160 : TypedTerm cData33157 cData10 :=
  (.snd cData33159)

def cData33161 : TypedTerm cData33157 cData9 :=
  (.snd cData33160)

def cData33162 : TypedTerm cData33157 cData8 :=
  (.bound (.succ .zero))

def cData33163 : TypedTerm cData33157 cData6 :=
  (.app cData33161 cData33162)

def cData33164 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33165 : TypedTerm cData33164 cData16 :=
  (.bound (.succ .zero))

def cData33166 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33167 : TypedTerm cData33166 cData15 :=
  (.bound .zero)

def cData33168 : TypedTerm cData33166 cData4 :=
  (.fst cData33167)

def cData33169 : TypedTerm cData33166 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData33170 : TypedTerm cData33166 cData4 :=
  .one

def cData33171 : TypedTerm cData33166 cData5 :=
  (.bound (.succ .zero))

def cData33172 : TypedTerm cData33166 cData4 :=
  (.fst cData33171)

def cData33173 : TypedTerm cData33166 cData5 :=
  (.snd cData33167)

def cData33174 : TypedTerm cData33166 cData4 :=
  (.fst cData33173)

def cData33175 : TypedTerm cData33166 cData4 :=
  (.star cData33174)

def cData33176 : TypedTerm cData33166 cData4 :=
  (.mul cData33172 cData33175)

def cData33177 : TypedTerm cData33166 cData4 :=
  (.snd cData33171)

def cData33178 : TypedTerm cData33166 cData4 :=
  (.snd cData33173)

def cData33179 : TypedTerm cData33166 cData4 :=
  (.star cData33178)

def cData33180 : TypedTerm cData33166 cData4 :=
  (.mul cData33177 cData33179)

def cData33181 : TypedTerm cData33166 cData4 :=
  (.add cData33176 cData33180)

def cData33182 : TypedTerm cData33166 cData4 :=
  (.add cData33170 cData33181)

def cData33183 : TypedTerm cData33166 cData4 :=
  (.mul cData33182 cData33182)

def cData33184 : TypedTerm cData33166 cData4 :=
  (.mul cData33183 cData33182)

def cData33185 : TypedTerm cData33166 cData4 :=
  (.neg cData33181)

def cData33186 : TypedTerm cData33166 cData4 :=
  (.add cData33170 cData33185)

def cData33187 : TypedTerm cData33166 cData4 :=
  (.mul cData33186 cData33186)

def cData33188 : TypedTerm cData33166 cData4 :=
  (.mul cData33187 cData33186)

def cData33189 : TypedTerm cData33166 cData4 :=
  (.inv cData33188)

def cData33190 : TypedTerm cData33166 cData4 :=
  (.ite cData33169 cData33184 cData33189)

def cData33191 : TypedTerm cData33166 cData4 :=
  (.mul cData33168 cData33190)

def cData33192 : TypedTerm cData33164 cData4 :=
  (.sum cData33165 cData33191)

def cData33193 : TypedTerm cData33157 cData6 :=
  (.lam cData33192)

def cData33194 : TypedFormula cData33157 :=
  (.eq cData33163 cData33193)

def cData33195 : TypedTerm cData33157 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33196 : TypedTerm cData33157 cData12 :=
  (.snd cData33195)

def cData33197 : TypedTerm cData33157 cData11 :=
  (.snd cData33196)

def cData33198 : TypedTerm cData33157 cData10 :=
  (.snd cData33197)

def cData33199 : TypedTerm cData33157 cData9 :=
  (.snd cData33198)

def cData33200 : TypedTerm cData33157 cData6 :=
  (.app cData33199 cData33162)

def cData33201 : TypedTerm cData33166 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData33202 : TypedTerm cData33166 cData11 :=
  (.snd cData33201)

def cData33203 : TypedTerm cData33166 cData10 :=
  (.snd cData33202)

def cData33204 : TypedTerm cData33166 cData5 :=
  (.fst cData33203)

def cData33205 : TypedTerm cData33166 cData4 :=
  (.fst cData33204)

def cData33206 : TypedTerm cData33166 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData33207 : TypedTerm cData33166 cData4 :=
  (.fst cData33206)

def cData33208 : TypedTerm cData33166 cData4 :=
  (.star cData33207)

def cData33209 : TypedTerm cData33166 cData4 :=
  (.mul cData33205 cData33208)

def cData33210 : TypedTerm cData33166 cData4 :=
  (.star cData33205)

def cData33211 : TypedTerm cData33166 cData4 :=
  (.mul cData33207 cData33210)

def cData33212 : TypedTerm cData33166 cData4 :=
  (.neg cData33211)

def cData33213 : TypedTerm cData33166 cData4 :=
  (.add cData33209 cData33212)

def cData33214 : TypedTerm cData33166 cData4 :=
  (.snd cData33204)

def cData33215 : TypedTerm cData33166 cData4 :=
  (.snd cData33206)

def cData33216 : TypedTerm cData33166 cData4 :=
  (.star cData33215)

def cData33217 : TypedTerm cData33166 cData4 :=
  (.mul cData33214 cData33216)

def cData33218 : TypedTerm cData33166 cData4 :=
  (.star cData33214)

def cData33219 : TypedTerm cData33166 cData4 :=
  (.mul cData33215 cData33218)

def cData33220 : TypedTerm cData33166 cData4 :=
  (.neg cData33219)

def cData33221 : TypedTerm cData33166 cData4 :=
  (.add cData33217 cData33220)

def cData33222 : TypedTerm cData33166 cData4 :=
  (.add cData33213 cData33221)

def cData33223 : TypedTerm cData33166 cData4 :=
  (.add cData33213 cData33222)

def cData33224 : TypedTerm cData33166 cData4 :=
  (.mul cData33223 cData33174)

def cData33225 : TypedTerm cData33166 cData4 :=
  (.mul cData33205 cData33216)

def cData33226 : TypedTerm cData33166 cData4 :=
  (.mul cData33207 cData33218)

def cData33227 : TypedTerm cData33166 cData4 :=
  (.neg cData33226)

def cData33228 : TypedTerm cData33166 cData4 :=
  (.add cData33225 cData33227)

def cData33229 : TypedTerm cData33166 cData4 :=
  (.mul cData33228 cData33178)

def cData33230 : TypedTerm cData33166 cData4 :=
  (.add cData33224 cData33229)

def cData33231 : TypedTerm cData33166 cData4 :=
  (.mul cData33214 cData33208)

def cData33232 : TypedTerm cData33166 cData4 :=
  (.mul cData33215 cData33210)

def cData33233 : TypedTerm cData33166 cData4 :=
  (.neg cData33232)

def cData33234 : TypedTerm cData33166 cData4 :=
  (.add cData33231 cData33233)

def cData33235 : TypedTerm cData33166 cData4 :=
  (.mul cData33234 cData33174)

def cData33236 : TypedTerm cData33166 cData4 :=
  (.add cData33221 cData33222)

def cData33237 : TypedTerm cData33166 cData4 :=
  (.mul cData33236 cData33178)

def cData33238 : TypedTerm cData33166 cData4 :=
  (.add cData33235 cData33237)

def cData33239 : TypedTerm cData33166 cData5 :=
  (.pair cData33230 cData33238)

def cData33240 : TypedTerm cData33166 cData4 :=
  (.fst cData33239)

def cData33241 : TypedTerm cData33166 cData4 :=
  (.star cData33240)

def cData33242 : TypedTerm cData33166 cData4 :=
  (.mul cData33172 cData33241)

def cData33243 : TypedTerm cData33166 cData4 :=
  (.snd cData33239)

def cData33244 : TypedTerm cData33166 cData4 :=
  (.star cData33243)

def cData33245 : TypedTerm cData33166 cData4 :=
  (.mul cData33177 cData33244)

def cData33246 : TypedTerm cData33166 cData4 :=
  (.add cData33242 cData33245)

def cData33247 : TypedTerm cData33166 cData4 :=
  (.add cData33170 cData33246)

def cData33248 : TypedTerm cData33166 cData4 :=
  (.mul cData33247 cData33247)

def cData33249 : TypedTerm cData33166 cData4 :=
  (.mul cData33248 cData33247)

def cData33250 : TypedTerm cData33166 cData4 :=
  (.neg cData33246)

def cData33251 : TypedTerm cData33166 cData4 :=
  (.add cData33170 cData33250)

def cData33252 : TypedTerm cData33166 cData4 :=
  (.mul cData33251 cData33251)

def cData33253 : TypedTerm cData33166 cData4 :=
  (.mul cData33252 cData33251)

def cData33254 : TypedTerm cData33166 cData4 :=
  (.inv cData33253)

def cData33255 : TypedTerm cData33166 cData4 :=
  (.ite cData33169 cData33249 cData33254)

def cData33256 : TypedTerm cData33166 cData4 :=
  (.mul cData33168 cData33255)

def cData33257 : TypedTerm cData33164 cData4 :=
  (.sum cData33165 cData33256)

def cData33258 : TypedTerm cData33157 cData6 :=
  (.lam cData33257)

def cData33259 : TypedFormula cData33157 :=
  (.eq cData33200 cData33258)

def cData33260 : TypedFormula cData33157 :=
  (.imp cData33194 cData33259)

def cData33261 : TypedFormula cData33156 :=
  (.all cData16 cData33260)

def cData33262 : TypedFormula cData32493 :=
  (.all cData8 cData33261)

def cData33263 : TypedFormula cData32493 :=
  (.conj cData33155 cData33262)

def cData33264 : TypedFormula cData32493 :=
  (.conj cData33124 cData33263)

def cData33265 : TypedFormula cData32493 :=
  (.conj cData33121 cData33264)

def cData33266 : TypedFormula cData32493 :=
  (.conj cData33118 cData33265)

def cData33267 : TypedFormula cData32493 :=
  (.conj cData33057 cData33266)

def cData33268 : TypedFormula cData32492 :=
  (.ex cData5 cData33267)

def cData33269 : TypedFormula cData32492 :=
  (.conj cData33034 cData33268)

def cData33270 : TypedFormula cData32492 :=
  (.conj cData33010 cData33269)

def cData33271 : TypedTerm cData32492 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData33272 : TypedTerm cData32492 cData4 :=
  (.fst cData33271)

def cData33273 : TypedTerm cData32492 cData4 :=
  (.mul cData33026 cData33272)

def cData33274 : TypedTerm cData32492 cData4 :=
  (.snd cData33271)

def cData33275 : TypedTerm cData32492 cData4 :=
  (.mul cData33029 cData33274)

def cData33276 : TypedTerm cData32492 cData4 :=
  (.add cData33273 cData33275)

def cData33277 : TypedFormula cData32492 :=
  (.eq cData33276 cData32920)

def cData33278 : TypedTerm cData32492 cData4 :=
  (.mul cData33025 cData33274)

def cData33279 : TypedTerm cData32492 cData4 :=
  (.mul cData33028 cData33272)

def cData33280 : TypedTerm cData32492 cData4 :=
  (.neg cData33279)

def cData33281 : TypedTerm cData32492 cData4 :=
  (.add cData33278 cData33280)

def cData33282 : TypedFormula cData32492 :=
  (.eq cData33281 cData33019)

def cData33283 : TypedFormula cData32492 :=
  (.conj cData33277 cData33282)

def cData33284 : TypedTerm cData32493 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33285 : TypedFormula cData32493 :=
  (.eq cData33041 cData33284)

def cData33286 : TypedFormula cData32493 :=
  (.imp cData33057 cData33285)

def cData33287 : TypedFormula cData32492 :=
  (.all cData5 cData33286)

def cData33288 : TypedFormula cData32492 :=
  (.conj cData33283 cData33287)

def cData33289 : TypedTerm cData32957 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData33290 : TypedTerm cData32957 cData11 :=
  (.snd cData33289)

def cData33291 : TypedTerm cData32957 cData10 :=
  (.snd cData33290)

def cData33292 : TypedTerm cData32957 cData9 :=
  (.snd cData33291)

def cData33293 : TypedTerm cData32957 cData6 :=
  (.app cData33292 cData32962)

def cData33294 : TypedFormula cData32957 :=
  (.eq cData33293 cData33007)

def cData33295 : TypedFormula cData32956 :=
  (.ex cData16 cData33294)

def cData33296 : TypedFormula cData32492 :=
  (.all cData8 cData33295)

def cData33297 : TypedFormula cData32492 :=
  (.conj cData33296 cData33034)

def cData33298 : List (TypedFormula cData32492) :=
  [cData32908, cData32928, cData32955, cData32996, cData33270, cData33288, cData33297]

def cData33299 : TypedTerm cData32561 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData33300 : TypedTerm cData32561 cData11 :=
  (.snd cData33299)

def cData33301 : TypedTerm cData32561 cData10 :=
  (.snd cData33300)

def cData33302 : TypedTerm cData32561 cData9 :=
  (.snd cData33301)

def cData33303 : TypedTerm cData32561 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData33304 : TypedTerm cData32561 cData6 :=
  (.app cData33302 cData33303)

def cData33305 : TypedTerm cData32562 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData33306 : List Ty :=
  [cData15, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33307 : TypedTerm cData33306 cData15 :=
  (.bound .zero)

def cData33308 : TypedTerm cData33306 cData4 :=
  (.fst cData33307)

def cData33309 : TypedTerm cData33306 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33310 : TypedTerm cData33306 cData4 :=
  .one

def cData33311 : TypedTerm cData33306 cData5 :=
  (.bound (.succ .zero))

def cData33312 : TypedTerm cData33306 cData4 :=
  (.fst cData33311)

def cData33313 : TypedTerm cData33306 cData5 :=
  (.snd cData33307)

def cData33314 : TypedTerm cData33306 cData4 :=
  (.fst cData33313)

def cData33315 : TypedTerm cData33306 cData4 :=
  (.star cData33314)

def cData33316 : TypedTerm cData33306 cData4 :=
  (.mul cData33312 cData33315)

def cData33317 : TypedTerm cData33306 cData4 :=
  (.snd cData33311)

def cData33318 : TypedTerm cData33306 cData4 :=
  (.snd cData33313)

def cData33319 : TypedTerm cData33306 cData4 :=
  (.star cData33318)

def cData33320 : TypedTerm cData33306 cData4 :=
  (.mul cData33317 cData33319)

def cData33321 : TypedTerm cData33306 cData4 :=
  (.add cData33316 cData33320)

def cData33322 : TypedTerm cData33306 cData4 :=
  (.add cData33310 cData33321)

def cData33323 : TypedTerm cData33306 cData4 :=
  (.mul cData33322 cData33322)

def cData33324 : TypedTerm cData33306 cData4 :=
  (.mul cData33323 cData33322)

def cData33325 : TypedTerm cData33306 cData4 :=
  (.neg cData33321)

def cData33326 : TypedTerm cData33306 cData4 :=
  (.add cData33310 cData33325)

def cData33327 : TypedTerm cData33306 cData4 :=
  (.mul cData33326 cData33326)

def cData33328 : TypedTerm cData33306 cData4 :=
  (.mul cData33327 cData33326)

def cData33329 : TypedTerm cData33306 cData4 :=
  (.inv cData33328)

def cData33330 : TypedTerm cData33306 cData4 :=
  (.ite cData33309 cData33324 cData33329)

def cData33331 : TypedTerm cData33306 cData4 :=
  (.mul cData33308 cData33330)

def cData33332 : TypedTerm cData32562 cData4 :=
  (.sum cData33305 cData33331)

def cData33333 : TypedTerm cData32561 cData6 :=
  (.lam cData33332)

def cData33334 : TypedFormula cData32561 :=
  (.eq cData33304 cData33333)

def cData33335 : TypedTerm cData32561 cData5 :=
  (.fst cData33301)

def cData33336 : TypedTerm cData32561 cData4 :=
  (.fst cData33335)

def cData33337 : TypedTerm cData32561 cData4 :=
  (.star cData33336)

def cData33338 : TypedTerm cData32561 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData33339 : TypedTerm cData32561 cData4 :=
  (.fst cData33338)

def cData33340 : TypedTerm cData32561 cData4 :=
  (.mul cData33337 cData33339)

def cData33341 : TypedTerm cData32561 cData4 :=
  (.snd cData33335)

def cData33342 : TypedTerm cData32561 cData4 :=
  (.star cData33341)

def cData33343 : TypedTerm cData32561 cData4 :=
  (.snd cData33338)

def cData33344 : TypedTerm cData32561 cData4 :=
  (.mul cData33342 cData33343)

def cData33345 : TypedTerm cData32561 cData4 :=
  (.add cData33340 cData33344)

def cData33346 : TypedTerm cData32561 cData4 :=
  .zero

def cData33347 : TypedFormula cData32561 :=
  (.eq cData33345 cData33346)

def cData33348 : TypedTerm cData32561 cData4 :=
  (.mul cData33336 cData33343)

def cData33349 : TypedTerm cData32561 cData4 :=
  (.mul cData33341 cData33339)

def cData33350 : TypedTerm cData32561 cData4 :=
  (.neg cData33349)

def cData33351 : TypedTerm cData32561 cData4 :=
  (.add cData33348 cData33350)

def cData33352 : TypedTerm cData32561 cData4 :=
  (.fst cData33300)

def cData33353 : TypedFormula cData32561 :=
  (.eq cData33351 cData33352)

def cData33354 : TypedFormula cData32561 :=
  (.conj cData33347 cData33353)

def cData33355 : TypedTerm cData32561 cData7 :=
  (.fst cData33299)

def cData33356 : TypedTerm cData32563 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33357 : TypedTerm cData32563 cData4 :=
  (.mul cData32567 cData32611)

def cData33358 : TypedTerm cData32563 cData4 :=
  (.mul cData32585 cData32614)

def cData33359 : TypedTerm cData32563 cData4 :=
  (.add cData33357 cData33358)

def cData33360 : TypedTerm cData32563 cData4 :=
  (.add cData32565 cData33359)

def cData33361 : TypedTerm cData32563 cData4 :=
  (.mul cData33360 cData33360)

def cData33362 : TypedTerm cData32563 cData4 :=
  (.mul cData33361 cData33360)

def cData33363 : TypedTerm cData32563 cData4 :=
  (.neg cData33359)

def cData33364 : TypedTerm cData32563 cData4 :=
  (.add cData32565 cData33363)

def cData33365 : TypedTerm cData32563 cData4 :=
  (.mul cData33364 cData33364)

def cData33366 : TypedTerm cData32563 cData4 :=
  (.mul cData33365 cData33364)

def cData33367 : TypedTerm cData32563 cData4 :=
  (.inv cData33366)

def cData33368 : TypedTerm cData32563 cData4 :=
  (.ite cData33356 cData33362 cData33367)

def cData33369 : TypedTerm cData32562 cData6 :=
  (.lam cData33368)

def cData33370 : TypedTerm cData32561 cData7 :=
  (.lam cData33369)

def cData33371 : TypedFormula cData32561 :=
  (.eq cData33355 cData33370)

def cData33372 : TypedTerm cData32561 cData4 :=
  (.star cData33352)

def cData33373 : TypedTerm cData32561 cData4 :=
  (.mul cData33372 cData33352)

def cData33374 : TypedTerm cData32561 cData4 :=
  .one

def cData33375 : TypedFormula cData32561 :=
  (.eq cData33373 cData33374)

def cData33376 : TypedTerm cData32561 cData4 :=
  (.mul cData33337 cData33336)

def cData33377 : TypedTerm cData32561 cData4 :=
  (.mul cData33342 cData33341)

def cData33378 : TypedTerm cData32561 cData4 :=
  (.add cData33376 cData33377)

def cData33379 : TypedFormula cData32561 :=
  (.eq cData33378 cData33374)

def cData33380 : TypedFormula cData32561 :=
  (.conj cData33375 cData33379)

def cData33381 : TypedFormula cData32561 :=
  (.conj cData33371 cData33380)

def cData33382 : List Ty :=
  [cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33383 : List Ty :=
  [cData16, cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33384 : TypedTerm cData33383 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData33385 : TypedTerm cData33383 cData11 :=
  (.snd cData33384)

def cData33386 : TypedTerm cData33383 cData10 :=
  (.snd cData33385)

def cData33387 : TypedTerm cData33383 cData9 :=
  (.snd cData33386)

def cData33388 : TypedTerm cData33383 cData8 :=
  (.bound (.succ .zero))

def cData33389 : TypedTerm cData33383 cData6 :=
  (.app cData33387 cData33388)

def cData33390 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33391 : TypedTerm cData33390 cData16 :=
  (.bound (.succ .zero))

def cData33392 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33393 : TypedTerm cData33392 cData15 :=
  (.bound .zero)

def cData33394 : TypedTerm cData33392 cData4 :=
  (.fst cData33393)

def cData33395 : TypedTerm cData33392 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData33396 : TypedTerm cData33392 cData4 :=
  .one

def cData33397 : TypedTerm cData33392 cData5 :=
  (.bound (.succ .zero))

def cData33398 : TypedTerm cData33392 cData4 :=
  (.fst cData33397)

def cData33399 : TypedTerm cData33392 cData5 :=
  (.snd cData33393)

def cData33400 : TypedTerm cData33392 cData4 :=
  (.fst cData33399)

def cData33401 : TypedTerm cData33392 cData4 :=
  (.star cData33400)

def cData33402 : TypedTerm cData33392 cData4 :=
  (.mul cData33398 cData33401)

def cData33403 : TypedTerm cData33392 cData4 :=
  (.snd cData33397)

def cData33404 : TypedTerm cData33392 cData4 :=
  (.snd cData33399)

def cData33405 : TypedTerm cData33392 cData4 :=
  (.star cData33404)

def cData33406 : TypedTerm cData33392 cData4 :=
  (.mul cData33403 cData33405)

def cData33407 : TypedTerm cData33392 cData4 :=
  (.add cData33402 cData33406)

def cData33408 : TypedTerm cData33392 cData4 :=
  (.add cData33396 cData33407)

def cData33409 : TypedTerm cData33392 cData4 :=
  (.mul cData33408 cData33408)

def cData33410 : TypedTerm cData33392 cData4 :=
  (.mul cData33409 cData33408)

def cData33411 : TypedTerm cData33392 cData4 :=
  (.neg cData33407)

def cData33412 : TypedTerm cData33392 cData4 :=
  (.add cData33396 cData33411)

def cData33413 : TypedTerm cData33392 cData4 :=
  (.mul cData33412 cData33412)

def cData33414 : TypedTerm cData33392 cData4 :=
  (.mul cData33413 cData33412)

def cData33415 : TypedTerm cData33392 cData4 :=
  (.inv cData33414)

def cData33416 : TypedTerm cData33392 cData4 :=
  (.ite cData33395 cData33410 cData33415)

def cData33417 : TypedTerm cData33392 cData4 :=
  (.mul cData33394 cData33416)

def cData33418 : TypedTerm cData33390 cData4 :=
  (.sum cData33391 cData33417)

def cData33419 : TypedTerm cData33383 cData6 :=
  (.lam cData33418)

def cData33420 : TypedFormula cData33383 :=
  (.eq cData33389 cData33419)

def cData33421 : TypedFormula cData33382 :=
  (.ex cData16 cData33420)

def cData33422 : TypedFormula cData32561 :=
  (.all cData8 cData33421)

def cData33423 : TypedTerm cData33383 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33424 : TypedTerm cData33383 cData12 :=
  (.snd cData33423)

def cData33425 : TypedTerm cData33383 cData11 :=
  (.snd cData33424)

def cData33426 : TypedTerm cData33383 cData10 :=
  (.snd cData33425)

def cData33427 : TypedTerm cData33383 cData9 :=
  (.snd cData33426)

def cData33428 : TypedTerm cData33383 cData6 :=
  (.app cData33427 cData33388)

def cData33429 : TypedTerm cData33392 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData33430 : TypedTerm cData33392 cData4 :=
  (.ite cData33429 cData33410 cData33415)

def cData33431 : TypedTerm cData33392 cData4 :=
  (.mul cData33394 cData33430)

def cData33432 : TypedTerm cData33390 cData4 :=
  (.sum cData33391 cData33431)

def cData33433 : TypedTerm cData33383 cData6 :=
  (.lam cData33432)

def cData33434 : TypedFormula cData33383 :=
  (.eq cData33428 cData33433)

def cData33435 : TypedFormula cData33382 :=
  (.ex cData16 cData33434)

def cData33436 : TypedFormula cData32561 :=
  (.all cData8 cData33435)

def cData33437 : TypedTerm cData32561 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33438 : TypedTerm cData32561 cData7 :=
  (.fst cData33437)

def cData33439 : TypedTerm cData32563 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData33440 : TypedTerm cData32563 cData4 :=
  (.ite cData33439 cData33362 cData33367)

def cData33441 : TypedTerm cData32562 cData6 :=
  (.lam cData33440)

def cData33442 : TypedTerm cData32561 cData7 :=
  (.lam cData33441)

def cData33443 : TypedFormula cData32561 :=
  (.eq cData33438 cData33442)

def cData33444 : TypedTerm cData32561 cData11 :=
  (.snd cData33437)

def cData33445 : TypedTerm cData32561 cData4 :=
  (.fst cData33444)

def cData33446 : TypedTerm cData32561 cData4 :=
  (.star cData33445)

def cData33447 : TypedTerm cData32561 cData4 :=
  (.mul cData33446 cData33445)

def cData33448 : TypedFormula cData32561 :=
  (.eq cData33447 cData33374)

def cData33449 : TypedTerm cData32561 cData10 :=
  (.snd cData33444)

def cData33450 : TypedTerm cData32561 cData5 :=
  (.fst cData33449)

def cData33451 : TypedTerm cData32561 cData4 :=
  (.fst cData33450)

def cData33452 : TypedTerm cData32561 cData4 :=
  (.star cData33451)

def cData33453 : TypedTerm cData32561 cData4 :=
  (.mul cData33452 cData33451)

def cData33454 : TypedTerm cData32561 cData4 :=
  (.snd cData33450)

def cData33455 : TypedTerm cData32561 cData4 :=
  (.star cData33454)

def cData33456 : TypedTerm cData32561 cData4 :=
  (.mul cData33455 cData33454)

def cData33457 : TypedTerm cData32561 cData4 :=
  (.add cData33453 cData33456)

def cData33458 : TypedFormula cData32561 :=
  (.eq cData33457 cData33374)

def cData33459 : TypedFormula cData32561 :=
  (.conj cData33448 cData33458)

def cData33460 : TypedFormula cData32561 :=
  (.conj cData33443 cData33459)

def cData33461 : TypedTerm cData32562 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData33462 : TypedTerm cData32562 cData11 :=
  (.snd cData33461)

def cData33463 : TypedTerm cData32562 cData10 :=
  (.snd cData33462)

def cData33464 : TypedTerm cData32562 cData5 :=
  (.fst cData33463)

def cData33465 : TypedTerm cData32562 cData4 :=
  (.fst cData33464)

def cData33466 : TypedTerm cData32562 cData4 :=
  (.star cData33465)

def cData33467 : TypedTerm cData32562 cData5 :=
  (.bound .zero)

def cData33468 : TypedTerm cData32562 cData4 :=
  (.fst cData33467)

def cData33469 : TypedTerm cData32562 cData4 :=
  (.mul cData33466 cData33468)

def cData33470 : TypedTerm cData32562 cData4 :=
  (.snd cData33464)

def cData33471 : TypedTerm cData32562 cData4 :=
  (.star cData33470)

def cData33472 : TypedTerm cData32562 cData4 :=
  (.snd cData33467)

def cData33473 : TypedTerm cData32562 cData4 :=
  (.mul cData33471 cData33472)

def cData33474 : TypedTerm cData32562 cData4 :=
  (.add cData33469 cData33473)

def cData33475 : TypedTerm cData32562 cData4 :=
  .zero

def cData33476 : TypedFormula cData32562 :=
  (.eq cData33474 cData33475)

def cData33477 : TypedTerm cData32562 cData4 :=
  (.mul cData33465 cData33472)

def cData33478 : TypedTerm cData32562 cData4 :=
  (.mul cData33470 cData33468)

def cData33479 : TypedTerm cData32562 cData4 :=
  (.neg cData33478)

def cData33480 : TypedTerm cData32562 cData4 :=
  (.add cData33477 cData33479)

def cData33481 : TypedTerm cData32562 cData4 :=
  (.fst cData33462)

def cData33482 : TypedFormula cData32562 :=
  (.eq cData33480 cData33481)

def cData33483 : TypedFormula cData32562 :=
  (.conj cData33476 cData33482)

def cData33484 : TypedTerm cData32562 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33485 : TypedTerm cData32562 cData7 :=
  (.fst cData33484)

def cData33486 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33487 : TypedTerm cData33486 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData33488 : TypedTerm cData33486 cData7 :=
  (.fst cData33487)

def cData33489 : TypedTerm cData33486 cData11 :=
  (.snd cData33487)

def cData33490 : TypedTerm cData33486 cData10 :=
  (.snd cData33489)

def cData33491 : TypedTerm cData33486 cData5 :=
  (.fst cData33490)

def cData33492 : TypedTerm cData33486 cData4 :=
  (.fst cData33491)

def cData33493 : TypedTerm cData33486 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData33494 : TypedTerm cData33486 cData4 :=
  (.fst cData33493)

def cData33495 : TypedTerm cData33486 cData4 :=
  (.star cData33494)

def cData33496 : TypedTerm cData33486 cData4 :=
  (.mul cData33492 cData33495)

def cData33497 : TypedTerm cData33486 cData4 :=
  (.star cData33492)

def cData33498 : TypedTerm cData33486 cData4 :=
  (.mul cData33494 cData33497)

def cData33499 : TypedTerm cData33486 cData4 :=
  (.neg cData33498)

def cData33500 : TypedTerm cData33486 cData4 :=
  (.add cData33496 cData33499)

def cData33501 : TypedTerm cData33486 cData4 :=
  (.snd cData33491)

def cData33502 : TypedTerm cData33486 cData4 :=
  (.snd cData33493)

def cData33503 : TypedTerm cData33486 cData4 :=
  (.star cData33502)

def cData33504 : TypedTerm cData33486 cData4 :=
  (.mul cData33501 cData33503)

def cData33505 : TypedTerm cData33486 cData4 :=
  (.star cData33501)

def cData33506 : TypedTerm cData33486 cData4 :=
  (.mul cData33502 cData33505)

def cData33507 : TypedTerm cData33486 cData4 :=
  (.neg cData33506)

def cData33508 : TypedTerm cData33486 cData4 :=
  (.add cData33504 cData33507)

def cData33509 : TypedTerm cData33486 cData4 :=
  (.add cData33500 cData33508)

def cData33510 : TypedTerm cData33486 cData4 :=
  (.add cData33500 cData33509)

def cData33511 : TypedTerm cData33486 cData5 :=
  (.bound (.succ .zero))

def cData33512 : TypedTerm cData33486 cData4 :=
  (.fst cData33511)

def cData33513 : TypedTerm cData33486 cData4 :=
  (.mul cData33510 cData33512)

def cData33514 : TypedTerm cData33486 cData4 :=
  (.mul cData33492 cData33503)

def cData33515 : TypedTerm cData33486 cData4 :=
  (.mul cData33494 cData33505)

def cData33516 : TypedTerm cData33486 cData4 :=
  (.neg cData33515)

def cData33517 : TypedTerm cData33486 cData4 :=
  (.add cData33514 cData33516)

def cData33518 : TypedTerm cData33486 cData4 :=
  (.snd cData33511)

def cData33519 : TypedTerm cData33486 cData4 :=
  (.mul cData33517 cData33518)

def cData33520 : TypedTerm cData33486 cData4 :=
  (.add cData33513 cData33519)

def cData33521 : TypedTerm cData33486 cData4 :=
  (.mul cData33501 cData33495)

def cData33522 : TypedTerm cData33486 cData4 :=
  (.mul cData33502 cData33497)

def cData33523 : TypedTerm cData33486 cData4 :=
  (.neg cData33522)

def cData33524 : TypedTerm cData33486 cData4 :=
  (.add cData33521 cData33523)

def cData33525 : TypedTerm cData33486 cData4 :=
  (.mul cData33524 cData33512)

def cData33526 : TypedTerm cData33486 cData4 :=
  (.add cData33508 cData33509)

def cData33527 : TypedTerm cData33486 cData4 :=
  (.mul cData33526 cData33518)

def cData33528 : TypedTerm cData33486 cData4 :=
  (.add cData33525 cData33527)

def cData33529 : TypedTerm cData33486 cData5 :=
  (.pair cData33520 cData33528)

def cData33530 : TypedTerm cData33486 cData6 :=
  (.app cData33488 cData33529)

def cData33531 : TypedTerm cData33486 cData5 :=
  (.bound .zero)

def cData33532 : TypedTerm cData33486 cData4 :=
  (.fst cData33531)

def cData33533 : TypedTerm cData33486 cData4 :=
  (.mul cData33510 cData33532)

def cData33534 : TypedTerm cData33486 cData4 :=
  (.snd cData33531)

def cData33535 : TypedTerm cData33486 cData4 :=
  (.mul cData33517 cData33534)

def cData33536 : TypedTerm cData33486 cData4 :=
  (.add cData33533 cData33535)

def cData33537 : TypedTerm cData33486 cData4 :=
  (.mul cData33524 cData33532)

def cData33538 : TypedTerm cData33486 cData4 :=
  (.mul cData33526 cData33534)

def cData33539 : TypedTerm cData33486 cData4 :=
  (.add cData33537 cData33538)

def cData33540 : TypedTerm cData33486 cData5 :=
  (.pair cData33536 cData33539)

def cData33541 : TypedTerm cData33486 cData4 :=
  (.app cData33530 cData33540)

def cData33542 : TypedTerm cData32563 cData6 :=
  (.lam cData33541)

def cData33543 : TypedTerm cData32562 cData7 :=
  (.lam cData33542)

def cData33544 : TypedFormula cData32562 :=
  (.eq cData33485 cData33543)

def cData33545 : TypedTerm cData32562 cData12 :=
  (.snd cData33484)

def cData33546 : TypedTerm cData32562 cData7 :=
  (.fst cData33545)

def cData33547 : TypedFormula cData32562 :=
  (.eq cData33546 cData33485)

def cData33548 : TypedTerm cData32562 cData11 :=
  (.snd cData33545)

def cData33549 : TypedTerm cData32562 cData4 :=
  (.fst cData33548)

def cData33550 : TypedFormula cData32562 :=
  (.eq cData33549 cData33481)

def cData33551 : TypedTerm cData32562 cData10 :=
  (.snd cData33548)

def cData33552 : TypedTerm cData32562 cData5 :=
  (.fst cData33551)

def cData33553 : TypedTerm cData32562 cData4 :=
  (.star cData33468)

def cData33554 : TypedTerm cData32562 cData4 :=
  (.mul cData33465 cData33553)

def cData33555 : TypedTerm cData32562 cData4 :=
  (.mul cData33468 cData33466)

def cData33556 : TypedTerm cData32562 cData4 :=
  (.neg cData33555)

def cData33557 : TypedTerm cData32562 cData4 :=
  (.add cData33554 cData33556)

def cData33558 : TypedTerm cData32562 cData4 :=
  (.star cData33472)

def cData33559 : TypedTerm cData32562 cData4 :=
  (.mul cData33470 cData33558)

def cData33560 : TypedTerm cData32562 cData4 :=
  (.mul cData33472 cData33471)

def cData33561 : TypedTerm cData32562 cData4 :=
  (.neg cData33560)

def cData33562 : TypedTerm cData32562 cData4 :=
  (.add cData33559 cData33561)

def cData33563 : TypedTerm cData32562 cData4 :=
  (.add cData33557 cData33562)

def cData33564 : TypedTerm cData32562 cData4 :=
  (.add cData33557 cData33563)

def cData33565 : TypedTerm cData32562 cData4 :=
  (.mul cData33564 cData33465)

def cData33566 : TypedTerm cData32562 cData4 :=
  (.mul cData33465 cData33558)

def cData33567 : TypedTerm cData32562 cData4 :=
  (.mul cData33468 cData33471)

def cData33568 : TypedTerm cData32562 cData4 :=
  (.neg cData33567)

def cData33569 : TypedTerm cData32562 cData4 :=
  (.add cData33566 cData33568)

def cData33570 : TypedTerm cData32562 cData4 :=
  (.mul cData33569 cData33470)

def cData33571 : TypedTerm cData32562 cData4 :=
  (.add cData33565 cData33570)

def cData33572 : TypedTerm cData32562 cData4 :=
  (.mul cData33470 cData33553)

def cData33573 : TypedTerm cData32562 cData4 :=
  (.mul cData33472 cData33466)

def cData33574 : TypedTerm cData32562 cData4 :=
  (.neg cData33573)

def cData33575 : TypedTerm cData32562 cData4 :=
  (.add cData33572 cData33574)

def cData33576 : TypedTerm cData32562 cData4 :=
  (.mul cData33575 cData33465)

def cData33577 : TypedTerm cData32562 cData4 :=
  (.add cData33562 cData33563)

def cData33578 : TypedTerm cData32562 cData4 :=
  (.mul cData33577 cData33470)

def cData33579 : TypedTerm cData32562 cData4 :=
  (.add cData33576 cData33578)

def cData33580 : TypedTerm cData32562 cData5 :=
  (.pair cData33571 cData33579)

def cData33581 : TypedFormula cData32562 :=
  (.eq cData33552 cData33580)

def cData33582 : List Ty :=
  [cData8, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33583 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33584 : TypedTerm cData33583 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData33585 : TypedTerm cData33583 cData11 :=
  (.snd cData33584)

def cData33586 : TypedTerm cData33583 cData10 :=
  (.snd cData33585)

def cData33587 : TypedTerm cData33583 cData9 :=
  (.snd cData33586)

def cData33588 : TypedTerm cData33583 cData8 :=
  (.bound (.succ .zero))

def cData33589 : TypedTerm cData33583 cData6 :=
  (.app cData33587 cData33588)

def cData33590 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33591 : TypedTerm cData33590 cData16 :=
  (.bound (.succ .zero))

def cData33592 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33593 : TypedTerm cData33592 cData15 :=
  (.bound .zero)

def cData33594 : TypedTerm cData33592 cData4 :=
  (.fst cData33593)

def cData33595 : TypedTerm cData33592 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData33596 : TypedTerm cData33592 cData4 :=
  .one

def cData33597 : TypedTerm cData33592 cData5 :=
  (.bound (.succ .zero))

def cData33598 : TypedTerm cData33592 cData4 :=
  (.fst cData33597)

def cData33599 : TypedTerm cData33592 cData5 :=
  (.snd cData33593)

def cData33600 : TypedTerm cData33592 cData4 :=
  (.fst cData33599)

def cData33601 : TypedTerm cData33592 cData4 :=
  (.star cData33600)

def cData33602 : TypedTerm cData33592 cData4 :=
  (.mul cData33598 cData33601)

def cData33603 : TypedTerm cData33592 cData4 :=
  (.snd cData33597)

def cData33604 : TypedTerm cData33592 cData4 :=
  (.snd cData33599)

def cData33605 : TypedTerm cData33592 cData4 :=
  (.star cData33604)

def cData33606 : TypedTerm cData33592 cData4 :=
  (.mul cData33603 cData33605)

def cData33607 : TypedTerm cData33592 cData4 :=
  (.add cData33602 cData33606)

def cData33608 : TypedTerm cData33592 cData4 :=
  (.add cData33596 cData33607)

def cData33609 : TypedTerm cData33592 cData4 :=
  (.mul cData33608 cData33608)

def cData33610 : TypedTerm cData33592 cData4 :=
  (.mul cData33609 cData33608)

def cData33611 : TypedTerm cData33592 cData4 :=
  (.neg cData33607)

def cData33612 : TypedTerm cData33592 cData4 :=
  (.add cData33596 cData33611)

def cData33613 : TypedTerm cData33592 cData4 :=
  (.mul cData33612 cData33612)

def cData33614 : TypedTerm cData33592 cData4 :=
  (.mul cData33613 cData33612)

def cData33615 : TypedTerm cData33592 cData4 :=
  (.inv cData33614)

def cData33616 : TypedTerm cData33592 cData4 :=
  (.ite cData33595 cData33610 cData33615)

def cData33617 : TypedTerm cData33592 cData4 :=
  (.mul cData33594 cData33616)

def cData33618 : TypedTerm cData33590 cData4 :=
  (.sum cData33591 cData33617)

def cData33619 : TypedTerm cData33583 cData6 :=
  (.lam cData33618)

def cData33620 : TypedFormula cData33583 :=
  (.eq cData33589 cData33619)

def cData33621 : TypedTerm cData33583 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData33622 : TypedTerm cData33583 cData12 :=
  (.snd cData33621)

def cData33623 : TypedTerm cData33583 cData11 :=
  (.snd cData33622)

def cData33624 : TypedTerm cData33583 cData10 :=
  (.snd cData33623)

def cData33625 : TypedTerm cData33583 cData9 :=
  (.snd cData33624)

def cData33626 : TypedTerm cData33583 cData6 :=
  (.app cData33625 cData33588)

def cData33627 : TypedTerm cData33592 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData33628 : TypedTerm cData33592 cData11 :=
  (.snd cData33627)

def cData33629 : TypedTerm cData33592 cData10 :=
  (.snd cData33628)

def cData33630 : TypedTerm cData33592 cData5 :=
  (.fst cData33629)

def cData33631 : TypedTerm cData33592 cData4 :=
  (.fst cData33630)

def cData33632 : TypedTerm cData33592 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData33633 : TypedTerm cData33592 cData4 :=
  (.fst cData33632)

def cData33634 : TypedTerm cData33592 cData4 :=
  (.star cData33633)

def cData33635 : TypedTerm cData33592 cData4 :=
  (.mul cData33631 cData33634)

def cData33636 : TypedTerm cData33592 cData4 :=
  (.star cData33631)

def cData33637 : TypedTerm cData33592 cData4 :=
  (.mul cData33633 cData33636)

def cData33638 : TypedTerm cData33592 cData4 :=
  (.neg cData33637)

def cData33639 : TypedTerm cData33592 cData4 :=
  (.add cData33635 cData33638)

def cData33640 : TypedTerm cData33592 cData4 :=
  (.snd cData33630)

def cData33641 : TypedTerm cData33592 cData4 :=
  (.snd cData33632)

def cData33642 : TypedTerm cData33592 cData4 :=
  (.star cData33641)

def cData33643 : TypedTerm cData33592 cData4 :=
  (.mul cData33640 cData33642)

def cData33644 : TypedTerm cData33592 cData4 :=
  (.star cData33640)

def cData33645 : TypedTerm cData33592 cData4 :=
  (.mul cData33641 cData33644)

def cData33646 : TypedTerm cData33592 cData4 :=
  (.neg cData33645)

def cData33647 : TypedTerm cData33592 cData4 :=
  (.add cData33643 cData33646)

def cData33648 : TypedTerm cData33592 cData4 :=
  (.add cData33639 cData33647)

def cData33649 : TypedTerm cData33592 cData4 :=
  (.add cData33639 cData33648)

def cData33650 : TypedTerm cData33592 cData4 :=
  (.mul cData33649 cData33600)

def cData33651 : TypedTerm cData33592 cData4 :=
  (.mul cData33631 cData33642)

def cData33652 : TypedTerm cData33592 cData4 :=
  (.mul cData33633 cData33644)

def cData33653 : TypedTerm cData33592 cData4 :=
  (.neg cData33652)

def cData33654 : TypedTerm cData33592 cData4 :=
  (.add cData33651 cData33653)

def cData33655 : TypedTerm cData33592 cData4 :=
  (.mul cData33654 cData33604)

def cData33656 : TypedTerm cData33592 cData4 :=
  (.add cData33650 cData33655)

def cData33657 : TypedTerm cData33592 cData4 :=
  (.mul cData33640 cData33634)

def cData33658 : TypedTerm cData33592 cData4 :=
  (.mul cData33641 cData33636)

def cData33659 : TypedTerm cData33592 cData4 :=
  (.neg cData33658)

def cData33660 : TypedTerm cData33592 cData4 :=
  (.add cData33657 cData33659)

def cData33661 : TypedTerm cData33592 cData4 :=
  (.mul cData33660 cData33600)

def cData33662 : TypedTerm cData33592 cData4 :=
  (.add cData33647 cData33648)

def cData33663 : TypedTerm cData33592 cData4 :=
  (.mul cData33662 cData33604)

def cData33664 : TypedTerm cData33592 cData4 :=
  (.add cData33661 cData33663)

def cData33665 : TypedTerm cData33592 cData5 :=
  (.pair cData33656 cData33664)

def cData33666 : TypedTerm cData33592 cData4 :=
  (.fst cData33665)

def cData33667 : TypedTerm cData33592 cData4 :=
  (.star cData33666)

def cData33668 : TypedTerm cData33592 cData4 :=
  (.mul cData33598 cData33667)

def cData33669 : TypedTerm cData33592 cData4 :=
  (.snd cData33665)

def cData33670 : TypedTerm cData33592 cData4 :=
  (.star cData33669)

def cData33671 : TypedTerm cData33592 cData4 :=
  (.mul cData33603 cData33670)

def cData33672 : TypedTerm cData33592 cData4 :=
  (.add cData33668 cData33671)

def cData33673 : TypedTerm cData33592 cData4 :=
  (.add cData33596 cData33672)

def cData33674 : TypedTerm cData33592 cData4 :=
  (.mul cData33673 cData33673)

def cData33675 : TypedTerm cData33592 cData4 :=
  (.mul cData33674 cData33673)

def cData33676 : TypedTerm cData33592 cData4 :=
  (.neg cData33672)

def cData33677 : TypedTerm cData33592 cData4 :=
  (.add cData33596 cData33676)

def cData33678 : TypedTerm cData33592 cData4 :=
  (.mul cData33677 cData33677)

def cData33679 : TypedTerm cData33592 cData4 :=
  (.mul cData33678 cData33677)

def cData33680 : TypedTerm cData33592 cData4 :=
  (.inv cData33679)

def cData33681 : TypedTerm cData33592 cData4 :=
  (.ite cData33595 cData33675 cData33680)

def cData33682 : TypedTerm cData33592 cData4 :=
  (.mul cData33594 cData33681)

def cData33683 : TypedTerm cData33590 cData4 :=
  (.sum cData33591 cData33682)

def cData33684 : TypedTerm cData33583 cData6 :=
  (.lam cData33683)

def cData33685 : TypedFormula cData33583 :=
  (.eq cData33626 cData33684)

def cData33686 : TypedFormula cData33583 :=
  (.imp cData33620 cData33685)

def cData33687 : TypedFormula cData33582 :=
  (.all cData16 cData33686)

def cData33688 : TypedFormula cData32562 :=
  (.all cData8 cData33687)

def cData33689 : TypedFormula cData32562 :=
  (.conj cData33581 cData33688)

def cData33690 : TypedFormula cData32562 :=
  (.conj cData33550 cData33689)

def cData33691 : TypedFormula cData32562 :=
  (.conj cData33547 cData33690)

def cData33692 : TypedFormula cData32562 :=
  (.conj cData33544 cData33691)

def cData33693 : TypedFormula cData32562 :=
  (.conj cData33483 cData33692)

def cData33694 : TypedFormula cData32561 :=
  (.ex cData5 cData33693)

def cData33695 : TypedFormula cData32561 :=
  (.conj cData33460 cData33694)

def cData33696 : TypedFormula cData32561 :=
  (.conj cData33436 cData33695)

def cData33697 : TypedTerm cData32561 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33698 : TypedTerm cData32561 cData4 :=
  (.fst cData33697)

def cData33699 : TypedTerm cData32561 cData4 :=
  (.mul cData33452 cData33698)

def cData33700 : TypedTerm cData32561 cData4 :=
  (.snd cData33697)

def cData33701 : TypedTerm cData32561 cData4 :=
  (.mul cData33455 cData33700)

def cData33702 : TypedTerm cData32561 cData4 :=
  (.add cData33699 cData33701)

def cData33703 : TypedFormula cData32561 :=
  (.eq cData33702 cData33346)

def cData33704 : TypedTerm cData32561 cData4 :=
  (.mul cData33451 cData33700)

def cData33705 : TypedTerm cData32561 cData4 :=
  (.mul cData33454 cData33698)

def cData33706 : TypedTerm cData32561 cData4 :=
  (.neg cData33705)

def cData33707 : TypedTerm cData32561 cData4 :=
  (.add cData33704 cData33706)

def cData33708 : TypedFormula cData32561 :=
  (.eq cData33707 cData33445)

def cData33709 : TypedFormula cData32561 :=
  (.conj cData33703 cData33708)

def cData33710 : TypedTerm cData32562 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33711 : TypedFormula cData32562 :=
  (.eq cData33467 cData33710)

def cData33712 : TypedFormula cData32562 :=
  (.imp cData33483 cData33711)

def cData33713 : TypedFormula cData32561 :=
  (.all cData5 cData33712)

def cData33714 : TypedFormula cData32561 :=
  (.conj cData33709 cData33713)

def cData33715 : TypedTerm cData33383 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData33716 : TypedTerm cData33383 cData11 :=
  (.snd cData33715)

def cData33717 : TypedTerm cData33383 cData10 :=
  (.snd cData33716)

def cData33718 : TypedTerm cData33383 cData9 :=
  (.snd cData33717)

def cData33719 : TypedTerm cData33383 cData6 :=
  (.app cData33718 cData33388)

def cData33720 : TypedFormula cData33383 :=
  (.eq cData33719 cData33433)

def cData33721 : TypedFormula cData33382 :=
  (.ex cData16 cData33720)

def cData33722 : TypedFormula cData32561 :=
  (.all cData8 cData33721)

def cData33723 : TypedFormula cData32561 :=
  (.conj cData33722 cData33460)

def cData33724 : List (TypedFormula cData32561) :=
  [cData33334, cData33354, cData33381, cData33422, cData33696, cData33714, cData33723]

def cData33725 : TypedTerm cData32631 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData33726 : TypedTerm cData32631 cData11 :=
  (.snd cData33725)

def cData33727 : TypedTerm cData32631 cData10 :=
  (.snd cData33726)

def cData33728 : TypedTerm cData32631 cData9 :=
  (.snd cData33727)

def cData33729 : TypedTerm cData32631 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData33730 : TypedTerm cData32631 cData6 :=
  (.app cData33728 cData33729)

def cData33731 : TypedTerm cData32632 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData33732 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33733 : TypedTerm cData33732 cData15 :=
  (.bound .zero)

def cData33734 : TypedTerm cData33732 cData4 :=
  (.fst cData33733)

def cData33735 : TypedTerm cData33732 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33736 : TypedTerm cData33732 cData4 :=
  .one

def cData33737 : TypedTerm cData33732 cData5 :=
  (.bound (.succ .zero))

def cData33738 : TypedTerm cData33732 cData4 :=
  (.fst cData33737)

def cData33739 : TypedTerm cData33732 cData5 :=
  (.snd cData33733)

def cData33740 : TypedTerm cData33732 cData4 :=
  (.fst cData33739)

def cData33741 : TypedTerm cData33732 cData4 :=
  (.star cData33740)

def cData33742 : TypedTerm cData33732 cData4 :=
  (.mul cData33738 cData33741)

def cData33743 : TypedTerm cData33732 cData4 :=
  (.snd cData33737)

def cData33744 : TypedTerm cData33732 cData4 :=
  (.snd cData33739)

def cData33745 : TypedTerm cData33732 cData4 :=
  (.star cData33744)

def cData33746 : TypedTerm cData33732 cData4 :=
  (.mul cData33743 cData33745)

def cData33747 : TypedTerm cData33732 cData4 :=
  (.add cData33742 cData33746)

def cData33748 : TypedTerm cData33732 cData4 :=
  (.add cData33736 cData33747)

def cData33749 : TypedTerm cData33732 cData4 :=
  (.mul cData33748 cData33748)

def cData33750 : TypedTerm cData33732 cData4 :=
  (.mul cData33749 cData33748)

def cData33751 : TypedTerm cData33732 cData4 :=
  (.neg cData33747)

def cData33752 : TypedTerm cData33732 cData4 :=
  (.add cData33736 cData33751)

def cData33753 : TypedTerm cData33732 cData4 :=
  (.mul cData33752 cData33752)

def cData33754 : TypedTerm cData33732 cData4 :=
  (.mul cData33753 cData33752)

def cData33755 : TypedTerm cData33732 cData4 :=
  (.inv cData33754)

def cData33756 : TypedTerm cData33732 cData4 :=
  (.ite cData33735 cData33750 cData33755)

def cData33757 : TypedTerm cData33732 cData4 :=
  (.mul cData33734 cData33756)

def cData33758 : TypedTerm cData32632 cData4 :=
  (.sum cData33731 cData33757)

def cData33759 : TypedTerm cData32631 cData6 :=
  (.lam cData33758)

def cData33760 : TypedFormula cData32631 :=
  (.eq cData33730 cData33759)

def cData33761 : TypedTerm cData32631 cData5 :=
  (.fst cData33727)

def cData33762 : TypedTerm cData32631 cData4 :=
  (.fst cData33761)

def cData33763 : TypedTerm cData32631 cData4 :=
  (.star cData33762)

def cData33764 : TypedTerm cData32631 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData33765 : TypedTerm cData32631 cData4 :=
  (.fst cData33764)

def cData33766 : TypedTerm cData32631 cData4 :=
  (.mul cData33763 cData33765)

def cData33767 : TypedTerm cData32631 cData4 :=
  (.snd cData33761)

def cData33768 : TypedTerm cData32631 cData4 :=
  (.star cData33767)

def cData33769 : TypedTerm cData32631 cData4 :=
  (.snd cData33764)

def cData33770 : TypedTerm cData32631 cData4 :=
  (.mul cData33768 cData33769)

def cData33771 : TypedTerm cData32631 cData4 :=
  (.add cData33766 cData33770)

def cData33772 : TypedTerm cData32631 cData4 :=
  .zero

def cData33773 : TypedFormula cData32631 :=
  (.eq cData33771 cData33772)

def cData33774 : TypedTerm cData32631 cData4 :=
  (.mul cData33762 cData33769)

def cData33775 : TypedTerm cData32631 cData4 :=
  (.mul cData33767 cData33765)

def cData33776 : TypedTerm cData32631 cData4 :=
  (.neg cData33775)

def cData33777 : TypedTerm cData32631 cData4 :=
  (.add cData33774 cData33776)

def cData33778 : TypedTerm cData32631 cData4 :=
  (.fst cData33726)

def cData33779 : TypedFormula cData32631 :=
  (.eq cData33777 cData33778)

def cData33780 : TypedFormula cData32631 :=
  (.conj cData33773 cData33779)

def cData33781 : TypedTerm cData32631 cData7 :=
  (.fst cData33725)

def cData33782 : TypedTerm cData32633 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33783 : TypedTerm cData32633 cData4 :=
  (.mul cData32637 cData32681)

def cData33784 : TypedTerm cData32633 cData4 :=
  (.mul cData32655 cData32684)

def cData33785 : TypedTerm cData32633 cData4 :=
  (.add cData33783 cData33784)

def cData33786 : TypedTerm cData32633 cData4 :=
  (.add cData32635 cData33785)

def cData33787 : TypedTerm cData32633 cData4 :=
  (.mul cData33786 cData33786)

def cData33788 : TypedTerm cData32633 cData4 :=
  (.mul cData33787 cData33786)

def cData33789 : TypedTerm cData32633 cData4 :=
  (.neg cData33785)

def cData33790 : TypedTerm cData32633 cData4 :=
  (.add cData32635 cData33789)

def cData33791 : TypedTerm cData32633 cData4 :=
  (.mul cData33790 cData33790)

def cData33792 : TypedTerm cData32633 cData4 :=
  (.mul cData33791 cData33790)

def cData33793 : TypedTerm cData32633 cData4 :=
  (.inv cData33792)

def cData33794 : TypedTerm cData32633 cData4 :=
  (.ite cData33782 cData33788 cData33793)

def cData33795 : TypedTerm cData32632 cData6 :=
  (.lam cData33794)

def cData33796 : TypedTerm cData32631 cData7 :=
  (.lam cData33795)

def cData33797 : TypedFormula cData32631 :=
  (.eq cData33781 cData33796)

def cData33798 : TypedTerm cData32631 cData4 :=
  (.star cData33778)

def cData33799 : TypedTerm cData32631 cData4 :=
  (.mul cData33798 cData33778)

def cData33800 : TypedTerm cData32631 cData4 :=
  .one

def cData33801 : TypedFormula cData32631 :=
  (.eq cData33799 cData33800)

def cData33802 : TypedTerm cData32631 cData4 :=
  (.mul cData33763 cData33762)

def cData33803 : TypedTerm cData32631 cData4 :=
  (.mul cData33768 cData33767)

def cData33804 : TypedTerm cData32631 cData4 :=
  (.add cData33802 cData33803)

def cData33805 : TypedFormula cData32631 :=
  (.eq cData33804 cData33800)

def cData33806 : TypedFormula cData32631 :=
  (.conj cData33801 cData33805)

def cData33807 : TypedFormula cData32631 :=
  (.conj cData33797 cData33806)

def cData33808 : List Ty :=
  [cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33809 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33810 : TypedTerm cData33809 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData33811 : TypedTerm cData33809 cData11 :=
  (.snd cData33810)

def cData33812 : TypedTerm cData33809 cData10 :=
  (.snd cData33811)

def cData33813 : TypedTerm cData33809 cData9 :=
  (.snd cData33812)

def cData33814 : TypedTerm cData33809 cData8 :=
  (.bound (.succ .zero))

def cData33815 : TypedTerm cData33809 cData6 :=
  (.app cData33813 cData33814)

def cData33816 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33817 : TypedTerm cData33816 cData16 :=
  (.bound (.succ .zero))

def cData33818 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33819 : TypedTerm cData33818 cData15 :=
  (.bound .zero)

def cData33820 : TypedTerm cData33818 cData4 :=
  (.fst cData33819)

def cData33821 : TypedTerm cData33818 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData33822 : TypedTerm cData33818 cData4 :=
  .one

def cData33823 : TypedTerm cData33818 cData5 :=
  (.bound (.succ .zero))

def cData33824 : TypedTerm cData33818 cData4 :=
  (.fst cData33823)

def cData33825 : TypedTerm cData33818 cData5 :=
  (.snd cData33819)

def cData33826 : TypedTerm cData33818 cData4 :=
  (.fst cData33825)

def cData33827 : TypedTerm cData33818 cData4 :=
  (.star cData33826)

def cData33828 : TypedTerm cData33818 cData4 :=
  (.mul cData33824 cData33827)

def cData33829 : TypedTerm cData33818 cData4 :=
  (.snd cData33823)

def cData33830 : TypedTerm cData33818 cData4 :=
  (.snd cData33825)

def cData33831 : TypedTerm cData33818 cData4 :=
  (.star cData33830)

def cData33832 : TypedTerm cData33818 cData4 :=
  (.mul cData33829 cData33831)

def cData33833 : TypedTerm cData33818 cData4 :=
  (.add cData33828 cData33832)

def cData33834 : TypedTerm cData33818 cData4 :=
  (.add cData33822 cData33833)

def cData33835 : TypedTerm cData33818 cData4 :=
  (.mul cData33834 cData33834)

def cData33836 : TypedTerm cData33818 cData4 :=
  (.mul cData33835 cData33834)

def cData33837 : TypedTerm cData33818 cData4 :=
  (.neg cData33833)

def cData33838 : TypedTerm cData33818 cData4 :=
  (.add cData33822 cData33837)

def cData33839 : TypedTerm cData33818 cData4 :=
  (.mul cData33838 cData33838)

def cData33840 : TypedTerm cData33818 cData4 :=
  (.mul cData33839 cData33838)

def cData33841 : TypedTerm cData33818 cData4 :=
  (.inv cData33840)

def cData33842 : TypedTerm cData33818 cData4 :=
  (.ite cData33821 cData33836 cData33841)

def cData33843 : TypedTerm cData33818 cData4 :=
  (.mul cData33820 cData33842)

def cData33844 : TypedTerm cData33816 cData4 :=
  (.sum cData33817 cData33843)

def cData33845 : TypedTerm cData33809 cData6 :=
  (.lam cData33844)

def cData33846 : TypedFormula cData33809 :=
  (.eq cData33815 cData33845)

def cData33847 : TypedFormula cData33808 :=
  (.ex cData16 cData33846)

def cData33848 : TypedFormula cData32631 :=
  (.all cData8 cData33847)

def cData33849 : TypedTerm cData33809 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData33850 : TypedTerm cData33809 cData12 :=
  (.snd cData33849)

def cData33851 : TypedTerm cData33809 cData11 :=
  (.snd cData33850)

def cData33852 : TypedTerm cData33809 cData10 :=
  (.snd cData33851)

def cData33853 : TypedTerm cData33809 cData9 :=
  (.snd cData33852)

def cData33854 : TypedTerm cData33809 cData6 :=
  (.app cData33853 cData33814)

def cData33855 : TypedTerm cData33818 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData33856 : TypedTerm cData33818 cData4 :=
  (.ite cData33855 cData33836 cData33841)

def cData33857 : TypedTerm cData33818 cData4 :=
  (.mul cData33820 cData33856)

def cData33858 : TypedTerm cData33816 cData4 :=
  (.sum cData33817 cData33857)

def cData33859 : TypedTerm cData33809 cData6 :=
  (.lam cData33858)

def cData33860 : TypedFormula cData33809 :=
  (.eq cData33854 cData33859)

def cData33861 : TypedFormula cData33808 :=
  (.ex cData16 cData33860)

def cData33862 : TypedFormula cData32631 :=
  (.all cData8 cData33861)

def cData33863 : TypedTerm cData32631 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData33864 : TypedTerm cData32631 cData7 :=
  (.fst cData33863)

def cData33865 : TypedTerm cData32633 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData33866 : TypedTerm cData32633 cData4 :=
  (.ite cData33865 cData33788 cData33793)

def cData33867 : TypedTerm cData32632 cData6 :=
  (.lam cData33866)

def cData33868 : TypedTerm cData32631 cData7 :=
  (.lam cData33867)

def cData33869 : TypedFormula cData32631 :=
  (.eq cData33864 cData33868)

def cData33870 : TypedTerm cData32631 cData11 :=
  (.snd cData33863)

def cData33871 : TypedTerm cData32631 cData4 :=
  (.fst cData33870)

def cData33872 : TypedTerm cData32631 cData4 :=
  (.star cData33871)

def cData33873 : TypedTerm cData32631 cData4 :=
  (.mul cData33872 cData33871)

def cData33874 : TypedFormula cData32631 :=
  (.eq cData33873 cData33800)

def cData33875 : TypedTerm cData32631 cData10 :=
  (.snd cData33870)

def cData33876 : TypedTerm cData32631 cData5 :=
  (.fst cData33875)

def cData33877 : TypedTerm cData32631 cData4 :=
  (.fst cData33876)

def cData33878 : TypedTerm cData32631 cData4 :=
  (.star cData33877)

def cData33879 : TypedTerm cData32631 cData4 :=
  (.mul cData33878 cData33877)

def cData33880 : TypedTerm cData32631 cData4 :=
  (.snd cData33876)

def cData33881 : TypedTerm cData32631 cData4 :=
  (.star cData33880)

def cData33882 : TypedTerm cData32631 cData4 :=
  (.mul cData33881 cData33880)

def cData33883 : TypedTerm cData32631 cData4 :=
  (.add cData33879 cData33882)

def cData33884 : TypedFormula cData32631 :=
  (.eq cData33883 cData33800)

def cData33885 : TypedFormula cData32631 :=
  (.conj cData33874 cData33884)

def cData33886 : TypedFormula cData32631 :=
  (.conj cData33869 cData33885)

def cData33887 : TypedTerm cData32632 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData33888 : TypedTerm cData32632 cData11 :=
  (.snd cData33887)

def cData33889 : TypedTerm cData32632 cData10 :=
  (.snd cData33888)

def cData33890 : TypedTerm cData32632 cData5 :=
  (.fst cData33889)

def cData33891 : TypedTerm cData32632 cData4 :=
  (.fst cData33890)

def cData33892 : TypedTerm cData32632 cData4 :=
  (.star cData33891)

def cData33893 : TypedTerm cData32632 cData5 :=
  (.bound .zero)

def cData33894 : TypedTerm cData32632 cData4 :=
  (.fst cData33893)

def cData33895 : TypedTerm cData32632 cData4 :=
  (.mul cData33892 cData33894)

def cData33896 : TypedTerm cData32632 cData4 :=
  (.snd cData33890)

def cData33897 : TypedTerm cData32632 cData4 :=
  (.star cData33896)

def cData33898 : TypedTerm cData32632 cData4 :=
  (.snd cData33893)

def cData33899 : TypedTerm cData32632 cData4 :=
  (.mul cData33897 cData33898)

def cData33900 : TypedTerm cData32632 cData4 :=
  (.add cData33895 cData33899)

def cData33901 : TypedTerm cData32632 cData4 :=
  .zero

def cData33902 : TypedFormula cData32632 :=
  (.eq cData33900 cData33901)

def cData33903 : TypedTerm cData32632 cData4 :=
  (.mul cData33891 cData33898)

def cData33904 : TypedTerm cData32632 cData4 :=
  (.mul cData33896 cData33894)

def cData33905 : TypedTerm cData32632 cData4 :=
  (.neg cData33904)

def cData33906 : TypedTerm cData32632 cData4 :=
  (.add cData33903 cData33905)

def cData33907 : TypedTerm cData32632 cData4 :=
  (.fst cData33888)

def cData33908 : TypedFormula cData32632 :=
  (.eq cData33906 cData33907)

def cData33909 : TypedFormula cData32632 :=
  (.conj cData33902 cData33908)

def cData33910 : TypedTerm cData32632 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData33911 : TypedTerm cData32632 cData7 :=
  (.fst cData33910)

def cData33912 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData33913 : TypedTerm cData33912 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData33914 : TypedTerm cData33912 cData7 :=
  (.fst cData33913)

def cData33915 : TypedTerm cData33912 cData11 :=
  (.snd cData33913)

def cData33916 : TypedTerm cData33912 cData10 :=
  (.snd cData33915)

def cData33917 : TypedTerm cData33912 cData5 :=
  (.fst cData33916)

def cData33918 : TypedTerm cData33912 cData4 :=
  (.fst cData33917)

def cData33919 : TypedTerm cData33912 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData33920 : TypedTerm cData33912 cData4 :=
  (.fst cData33919)

def cData33921 : TypedTerm cData33912 cData4 :=
  (.star cData33920)

def cData33922 : TypedTerm cData33912 cData4 :=
  (.mul cData33918 cData33921)

def cData33923 : TypedTerm cData33912 cData4 :=
  (.star cData33918)

def cData33924 : TypedTerm cData33912 cData4 :=
  (.mul cData33920 cData33923)

def cData33925 : TypedTerm cData33912 cData4 :=
  (.neg cData33924)

def cData33926 : TypedTerm cData33912 cData4 :=
  (.add cData33922 cData33925)

def cData33927 : TypedTerm cData33912 cData4 :=
  (.snd cData33917)

def cData33928 : TypedTerm cData33912 cData4 :=
  (.snd cData33919)

def cData33929 : TypedTerm cData33912 cData4 :=
  (.star cData33928)

def cData33930 : TypedTerm cData33912 cData4 :=
  (.mul cData33927 cData33929)

def cData33931 : TypedTerm cData33912 cData4 :=
  (.star cData33927)

def cData33932 : TypedTerm cData33912 cData4 :=
  (.mul cData33928 cData33931)

def cData33933 : TypedTerm cData33912 cData4 :=
  (.neg cData33932)

def cData33934 : TypedTerm cData33912 cData4 :=
  (.add cData33930 cData33933)

def cData33935 : TypedTerm cData33912 cData4 :=
  (.add cData33926 cData33934)

def cData33936 : TypedTerm cData33912 cData4 :=
  (.add cData33926 cData33935)

def cData33937 : TypedTerm cData33912 cData5 :=
  (.bound (.succ .zero))

def cData33938 : TypedTerm cData33912 cData4 :=
  (.fst cData33937)

def cData33939 : TypedTerm cData33912 cData4 :=
  (.mul cData33936 cData33938)

def cData33940 : TypedTerm cData33912 cData4 :=
  (.mul cData33918 cData33929)

def cData33941 : TypedTerm cData33912 cData4 :=
  (.mul cData33920 cData33931)

def cData33942 : TypedTerm cData33912 cData4 :=
  (.neg cData33941)

def cData33943 : TypedTerm cData33912 cData4 :=
  (.add cData33940 cData33942)

def cData33944 : TypedTerm cData33912 cData4 :=
  (.snd cData33937)

def cData33945 : TypedTerm cData33912 cData4 :=
  (.mul cData33943 cData33944)

def cData33946 : TypedTerm cData33912 cData4 :=
  (.add cData33939 cData33945)

def cData33947 : TypedTerm cData33912 cData4 :=
  (.mul cData33927 cData33921)

def cData33948 : TypedTerm cData33912 cData4 :=
  (.mul cData33928 cData33923)

def cData33949 : TypedTerm cData33912 cData4 :=
  (.neg cData33948)

def cData33950 : TypedTerm cData33912 cData4 :=
  (.add cData33947 cData33949)

def cData33951 : TypedTerm cData33912 cData4 :=
  (.mul cData33950 cData33938)

def cData33952 : TypedTerm cData33912 cData4 :=
  (.add cData33934 cData33935)

def cData33953 : TypedTerm cData33912 cData4 :=
  (.mul cData33952 cData33944)

def cData33954 : TypedTerm cData33912 cData4 :=
  (.add cData33951 cData33953)

def cData33955 : TypedTerm cData33912 cData5 :=
  (.pair cData33946 cData33954)

def cData33956 : TypedTerm cData33912 cData6 :=
  (.app cData33914 cData33955)

def cData33957 : TypedTerm cData33912 cData5 :=
  (.bound .zero)

def cData33958 : TypedTerm cData33912 cData4 :=
  (.fst cData33957)

def cData33959 : TypedTerm cData33912 cData4 :=
  (.mul cData33936 cData33958)

def cData33960 : TypedTerm cData33912 cData4 :=
  (.snd cData33957)

def cData33961 : TypedTerm cData33912 cData4 :=
  (.mul cData33943 cData33960)

def cData33962 : TypedTerm cData33912 cData4 :=
  (.add cData33959 cData33961)

def cData33963 : TypedTerm cData33912 cData4 :=
  (.mul cData33950 cData33958)

def cData33964 : TypedTerm cData33912 cData4 :=
  (.mul cData33952 cData33960)

def cData33965 : TypedTerm cData33912 cData4 :=
  (.add cData33963 cData33964)

def cData33966 : TypedTerm cData33912 cData5 :=
  (.pair cData33962 cData33965)

def cData33967 : TypedTerm cData33912 cData4 :=
  (.app cData33956 cData33966)

def cData33968 : TypedTerm cData32633 cData6 :=
  (.lam cData33967)

def cData33969 : TypedTerm cData32632 cData7 :=
  (.lam cData33968)

def cData33970 : TypedFormula cData32632 :=
  (.eq cData33911 cData33969)

def cData33971 : TypedTerm cData32632 cData12 :=
  (.snd cData33910)

def cData33972 : TypedTerm cData32632 cData7 :=
  (.fst cData33971)

def cData33973 : TypedFormula cData32632 :=
  (.eq cData33972 cData33911)

def cData33974 : TypedTerm cData32632 cData11 :=
  (.snd cData33971)

def cData33975 : TypedTerm cData32632 cData4 :=
  (.fst cData33974)

def cData33976 : TypedFormula cData32632 :=
  (.eq cData33975 cData33907)

def cData33977 : TypedTerm cData32632 cData10 :=
  (.snd cData33974)

def cData33978 : TypedTerm cData32632 cData5 :=
  (.fst cData33977)

def cData33979 : TypedTerm cData32632 cData4 :=
  (.star cData33894)

def cData33980 : TypedTerm cData32632 cData4 :=
  (.mul cData33891 cData33979)

def cData33981 : TypedTerm cData32632 cData4 :=
  (.mul cData33894 cData33892)

def cData33982 : TypedTerm cData32632 cData4 :=
  (.neg cData33981)

def cData33983 : TypedTerm cData32632 cData4 :=
  (.add cData33980 cData33982)

def cData33984 : TypedTerm cData32632 cData4 :=
  (.star cData33898)

def cData33985 : TypedTerm cData32632 cData4 :=
  (.mul cData33896 cData33984)

def cData33986 : TypedTerm cData32632 cData4 :=
  (.mul cData33898 cData33897)

def cData33987 : TypedTerm cData32632 cData4 :=
  (.neg cData33986)

def cData33988 : TypedTerm cData32632 cData4 :=
  (.add cData33985 cData33987)

def cData33989 : TypedTerm cData32632 cData4 :=
  (.add cData33983 cData33988)

def cData33990 : TypedTerm cData32632 cData4 :=
  (.add cData33983 cData33989)

def cData33991 : TypedTerm cData32632 cData4 :=
  (.mul cData33990 cData33891)

def cData33992 : TypedTerm cData32632 cData4 :=
  (.mul cData33891 cData33984)

def cData33993 : TypedTerm cData32632 cData4 :=
  (.mul cData33894 cData33897)

def cData33994 : TypedTerm cData32632 cData4 :=
  (.neg cData33993)

def cData33995 : TypedTerm cData32632 cData4 :=
  (.add cData33992 cData33994)

def cData33996 : TypedTerm cData32632 cData4 :=
  (.mul cData33995 cData33896)

def cData33997 : TypedTerm cData32632 cData4 :=
  (.add cData33991 cData33996)

def cData33998 : TypedTerm cData32632 cData4 :=
  (.mul cData33896 cData33979)

def cData33999 : TypedTerm cData32632 cData4 :=
  (.mul cData33898 cData33892)

def cData34000 : TypedTerm cData32632 cData4 :=
  (.neg cData33999)

def cData34001 : TypedTerm cData32632 cData4 :=
  (.add cData33998 cData34000)

def cData34002 : TypedTerm cData32632 cData4 :=
  (.mul cData34001 cData33891)

def cData34003 : TypedTerm cData32632 cData4 :=
  (.add cData33988 cData33989)

def cData34004 : TypedTerm cData32632 cData4 :=
  (.mul cData34003 cData33896)

def cData34005 : TypedTerm cData32632 cData4 :=
  (.add cData34002 cData34004)

def cData34006 : TypedTerm cData32632 cData5 :=
  (.pair cData33997 cData34005)

def cData34007 : TypedFormula cData32632 :=
  (.eq cData33978 cData34006)

def cData34008 : List Ty :=
  [cData8, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34009 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34010 : TypedTerm cData34009 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData34011 : TypedTerm cData34009 cData11 :=
  (.snd cData34010)

def cData34012 : TypedTerm cData34009 cData10 :=
  (.snd cData34011)

def cData34013 : TypedTerm cData34009 cData9 :=
  (.snd cData34012)

def cData34014 : TypedTerm cData34009 cData8 :=
  (.bound (.succ .zero))

def cData34015 : TypedTerm cData34009 cData6 :=
  (.app cData34013 cData34014)

def cData34016 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34017 : TypedTerm cData34016 cData16 :=
  (.bound (.succ .zero))

def cData34018 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34019 : TypedTerm cData34018 cData15 :=
  (.bound .zero)

def cData34020 : TypedTerm cData34018 cData4 :=
  (.fst cData34019)

def cData34021 : TypedTerm cData34018 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData34022 : TypedTerm cData34018 cData4 :=
  .one

def cData34023 : TypedTerm cData34018 cData5 :=
  (.bound (.succ .zero))

def cData34024 : TypedTerm cData34018 cData4 :=
  (.fst cData34023)

def cData34025 : TypedTerm cData34018 cData5 :=
  (.snd cData34019)

def cData34026 : TypedTerm cData34018 cData4 :=
  (.fst cData34025)

def cData34027 : TypedTerm cData34018 cData4 :=
  (.star cData34026)

def cData34028 : TypedTerm cData34018 cData4 :=
  (.mul cData34024 cData34027)

def cData34029 : TypedTerm cData34018 cData4 :=
  (.snd cData34023)

def cData34030 : TypedTerm cData34018 cData4 :=
  (.snd cData34025)

def cData34031 : TypedTerm cData34018 cData4 :=
  (.star cData34030)

def cData34032 : TypedTerm cData34018 cData4 :=
  (.mul cData34029 cData34031)

def cData34033 : TypedTerm cData34018 cData4 :=
  (.add cData34028 cData34032)

def cData34034 : TypedTerm cData34018 cData4 :=
  (.add cData34022 cData34033)

def cData34035 : TypedTerm cData34018 cData4 :=
  (.mul cData34034 cData34034)

def cData34036 : TypedTerm cData34018 cData4 :=
  (.mul cData34035 cData34034)

def cData34037 : TypedTerm cData34018 cData4 :=
  (.neg cData34033)

def cData34038 : TypedTerm cData34018 cData4 :=
  (.add cData34022 cData34037)

def cData34039 : TypedTerm cData34018 cData4 :=
  (.mul cData34038 cData34038)

def cData34040 : TypedTerm cData34018 cData4 :=
  (.mul cData34039 cData34038)

def cData34041 : TypedTerm cData34018 cData4 :=
  (.inv cData34040)

def cData34042 : TypedTerm cData34018 cData4 :=
  (.ite cData34021 cData34036 cData34041)

def cData34043 : TypedTerm cData34018 cData4 :=
  (.mul cData34020 cData34042)

def cData34044 : TypedTerm cData34016 cData4 :=
  (.sum cData34017 cData34043)

def cData34045 : TypedTerm cData34009 cData6 :=
  (.lam cData34044)

def cData34046 : TypedFormula cData34009 :=
  (.eq cData34015 cData34045)

def cData34047 : TypedTerm cData34009 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34048 : TypedTerm cData34009 cData12 :=
  (.snd cData34047)

def cData34049 : TypedTerm cData34009 cData11 :=
  (.snd cData34048)

def cData34050 : TypedTerm cData34009 cData10 :=
  (.snd cData34049)

def cData34051 : TypedTerm cData34009 cData9 :=
  (.snd cData34050)

def cData34052 : TypedTerm cData34009 cData6 :=
  (.app cData34051 cData34014)

def cData34053 : TypedTerm cData34018 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData34054 : TypedTerm cData34018 cData11 :=
  (.snd cData34053)

def cData34055 : TypedTerm cData34018 cData10 :=
  (.snd cData34054)

def cData34056 : TypedTerm cData34018 cData5 :=
  (.fst cData34055)

def cData34057 : TypedTerm cData34018 cData4 :=
  (.fst cData34056)

def cData34058 : TypedTerm cData34018 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData34059 : TypedTerm cData34018 cData4 :=
  (.fst cData34058)

def cData34060 : TypedTerm cData34018 cData4 :=
  (.star cData34059)

def cData34061 : TypedTerm cData34018 cData4 :=
  (.mul cData34057 cData34060)

def cData34062 : TypedTerm cData34018 cData4 :=
  (.star cData34057)

def cData34063 : TypedTerm cData34018 cData4 :=
  (.mul cData34059 cData34062)

def cData34064 : TypedTerm cData34018 cData4 :=
  (.neg cData34063)

def cData34065 : TypedTerm cData34018 cData4 :=
  (.add cData34061 cData34064)

def cData34066 : TypedTerm cData34018 cData4 :=
  (.snd cData34056)

def cData34067 : TypedTerm cData34018 cData4 :=
  (.snd cData34058)

def cData34068 : TypedTerm cData34018 cData4 :=
  (.star cData34067)

def cData34069 : TypedTerm cData34018 cData4 :=
  (.mul cData34066 cData34068)

def cData34070 : TypedTerm cData34018 cData4 :=
  (.star cData34066)

def cData34071 : TypedTerm cData34018 cData4 :=
  (.mul cData34067 cData34070)

def cData34072 : TypedTerm cData34018 cData4 :=
  (.neg cData34071)

def cData34073 : TypedTerm cData34018 cData4 :=
  (.add cData34069 cData34072)

def cData34074 : TypedTerm cData34018 cData4 :=
  (.add cData34065 cData34073)

def cData34075 : TypedTerm cData34018 cData4 :=
  (.add cData34065 cData34074)

def cData34076 : TypedTerm cData34018 cData4 :=
  (.mul cData34075 cData34026)

def cData34077 : TypedTerm cData34018 cData4 :=
  (.mul cData34057 cData34068)

def cData34078 : TypedTerm cData34018 cData4 :=
  (.mul cData34059 cData34070)

def cData34079 : TypedTerm cData34018 cData4 :=
  (.neg cData34078)

def cData34080 : TypedTerm cData34018 cData4 :=
  (.add cData34077 cData34079)

def cData34081 : TypedTerm cData34018 cData4 :=
  (.mul cData34080 cData34030)

def cData34082 : TypedTerm cData34018 cData4 :=
  (.add cData34076 cData34081)

def cData34083 : TypedTerm cData34018 cData4 :=
  (.mul cData34066 cData34060)

def cData34084 : TypedTerm cData34018 cData4 :=
  (.mul cData34067 cData34062)

def cData34085 : TypedTerm cData34018 cData4 :=
  (.neg cData34084)

def cData34086 : TypedTerm cData34018 cData4 :=
  (.add cData34083 cData34085)

def cData34087 : TypedTerm cData34018 cData4 :=
  (.mul cData34086 cData34026)

def cData34088 : TypedTerm cData34018 cData4 :=
  (.add cData34073 cData34074)

def cData34089 : TypedTerm cData34018 cData4 :=
  (.mul cData34088 cData34030)

def cData34090 : TypedTerm cData34018 cData4 :=
  (.add cData34087 cData34089)

def cData34091 : TypedTerm cData34018 cData5 :=
  (.pair cData34082 cData34090)

def cData34092 : TypedTerm cData34018 cData4 :=
  (.fst cData34091)

def cData34093 : TypedTerm cData34018 cData4 :=
  (.star cData34092)

def cData34094 : TypedTerm cData34018 cData4 :=
  (.mul cData34024 cData34093)

def cData34095 : TypedTerm cData34018 cData4 :=
  (.snd cData34091)

def cData34096 : TypedTerm cData34018 cData4 :=
  (.star cData34095)

def cData34097 : TypedTerm cData34018 cData4 :=
  (.mul cData34029 cData34096)

def cData34098 : TypedTerm cData34018 cData4 :=
  (.add cData34094 cData34097)

def cData34099 : TypedTerm cData34018 cData4 :=
  (.add cData34022 cData34098)

def cData34100 : TypedTerm cData34018 cData4 :=
  (.mul cData34099 cData34099)

def cData34101 : TypedTerm cData34018 cData4 :=
  (.mul cData34100 cData34099)

def cData34102 : TypedTerm cData34018 cData4 :=
  (.neg cData34098)

def cData34103 : TypedTerm cData34018 cData4 :=
  (.add cData34022 cData34102)

def cData34104 : TypedTerm cData34018 cData4 :=
  (.mul cData34103 cData34103)

def cData34105 : TypedTerm cData34018 cData4 :=
  (.mul cData34104 cData34103)

def cData34106 : TypedTerm cData34018 cData4 :=
  (.inv cData34105)

def cData34107 : TypedTerm cData34018 cData4 :=
  (.ite cData34021 cData34101 cData34106)

def cData34108 : TypedTerm cData34018 cData4 :=
  (.mul cData34020 cData34107)

def cData34109 : TypedTerm cData34016 cData4 :=
  (.sum cData34017 cData34108)

def cData34110 : TypedTerm cData34009 cData6 :=
  (.lam cData34109)

def cData34111 : TypedFormula cData34009 :=
  (.eq cData34052 cData34110)

def cData34112 : TypedFormula cData34009 :=
  (.imp cData34046 cData34111)

def cData34113 : TypedFormula cData34008 :=
  (.all cData16 cData34112)

def cData34114 : TypedFormula cData32632 :=
  (.all cData8 cData34113)

def cData34115 : TypedFormula cData32632 :=
  (.conj cData34007 cData34114)

def cData34116 : TypedFormula cData32632 :=
  (.conj cData33976 cData34115)

def cData34117 : TypedFormula cData32632 :=
  (.conj cData33973 cData34116)

def cData34118 : TypedFormula cData32632 :=
  (.conj cData33970 cData34117)

def cData34119 : TypedFormula cData32632 :=
  (.conj cData33909 cData34118)

def cData34120 : TypedFormula cData32631 :=
  (.ex cData5 cData34119)

def cData34121 : TypedFormula cData32631 :=
  (.conj cData33886 cData34120)

def cData34122 : TypedFormula cData32631 :=
  (.conj cData33862 cData34121)

def cData34123 : TypedTerm cData32631 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData34124 : TypedTerm cData32631 cData4 :=
  (.fst cData34123)

def cData34125 : TypedTerm cData32631 cData4 :=
  (.mul cData33878 cData34124)

def cData34126 : TypedTerm cData32631 cData4 :=
  (.snd cData34123)

def cData34127 : TypedTerm cData32631 cData4 :=
  (.mul cData33881 cData34126)

def cData34128 : TypedTerm cData32631 cData4 :=
  (.add cData34125 cData34127)

def cData34129 : TypedFormula cData32631 :=
  (.eq cData34128 cData33772)

def cData34130 : TypedTerm cData32631 cData4 :=
  (.mul cData33877 cData34126)

def cData34131 : TypedTerm cData32631 cData4 :=
  (.mul cData33880 cData34124)

def cData34132 : TypedTerm cData32631 cData4 :=
  (.neg cData34131)

def cData34133 : TypedTerm cData32631 cData4 :=
  (.add cData34130 cData34132)

def cData34134 : TypedFormula cData32631 :=
  (.eq cData34133 cData33871)

def cData34135 : TypedFormula cData32631 :=
  (.conj cData34129 cData34134)

def cData34136 : TypedTerm cData32632 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData34137 : TypedFormula cData32632 :=
  (.eq cData33893 cData34136)

def cData34138 : TypedFormula cData32632 :=
  (.imp cData33909 cData34137)

def cData34139 : TypedFormula cData32631 :=
  (.all cData5 cData34138)

def cData34140 : TypedFormula cData32631 :=
  (.conj cData34135 cData34139)

def cData34141 : TypedTerm cData33809 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData34142 : TypedTerm cData33809 cData11 :=
  (.snd cData34141)

def cData34143 : TypedTerm cData33809 cData10 :=
  (.snd cData34142)

def cData34144 : TypedTerm cData33809 cData9 :=
  (.snd cData34143)

def cData34145 : TypedTerm cData33809 cData6 :=
  (.app cData34144 cData33814)

def cData34146 : TypedFormula cData33809 :=
  (.eq cData34145 cData33859)

def cData34147 : TypedFormula cData33808 :=
  (.ex cData16 cData34146)

def cData34148 : TypedFormula cData32631 :=
  (.all cData8 cData34147)

def cData34149 : TypedFormula cData32631 :=
  (.conj cData34148 cData33886)

def cData34150 : List (TypedFormula cData32631) :=
  [cData33760, cData33780, cData33807, cData33848, cData34122, cData34140, cData34149]

def cData34151 : TypedTerm cData32702 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData34152 : TypedTerm cData32702 cData11 :=
  (.snd cData34151)

def cData34153 : TypedTerm cData32702 cData10 :=
  (.snd cData34152)

def cData34154 : TypedTerm cData32702 cData9 :=
  (.snd cData34153)

def cData34155 : TypedTerm cData32702 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData34156 : TypedTerm cData32702 cData6 :=
  (.app cData34154 cData34155)

def cData34157 : TypedTerm cData32703 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData34158 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34159 : TypedTerm cData34158 cData15 :=
  (.bound .zero)

def cData34160 : TypedTerm cData34158 cData4 :=
  (.fst cData34159)

def cData34161 : TypedTerm cData34158 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData34162 : TypedTerm cData34158 cData4 :=
  .one

def cData34163 : TypedTerm cData34158 cData5 :=
  (.bound (.succ .zero))

def cData34164 : TypedTerm cData34158 cData4 :=
  (.fst cData34163)

def cData34165 : TypedTerm cData34158 cData5 :=
  (.snd cData34159)

def cData34166 : TypedTerm cData34158 cData4 :=
  (.fst cData34165)

def cData34167 : TypedTerm cData34158 cData4 :=
  (.star cData34166)

def cData34168 : TypedTerm cData34158 cData4 :=
  (.mul cData34164 cData34167)

def cData34169 : TypedTerm cData34158 cData4 :=
  (.snd cData34163)

def cData34170 : TypedTerm cData34158 cData4 :=
  (.snd cData34165)

def cData34171 : TypedTerm cData34158 cData4 :=
  (.star cData34170)

def cData34172 : TypedTerm cData34158 cData4 :=
  (.mul cData34169 cData34171)

def cData34173 : TypedTerm cData34158 cData4 :=
  (.add cData34168 cData34172)

def cData34174 : TypedTerm cData34158 cData4 :=
  (.add cData34162 cData34173)

def cData34175 : TypedTerm cData34158 cData4 :=
  (.mul cData34174 cData34174)

def cData34176 : TypedTerm cData34158 cData4 :=
  (.mul cData34175 cData34174)

def cData34177 : TypedTerm cData34158 cData4 :=
  (.neg cData34173)

def cData34178 : TypedTerm cData34158 cData4 :=
  (.add cData34162 cData34177)

def cData34179 : TypedTerm cData34158 cData4 :=
  (.mul cData34178 cData34178)

def cData34180 : TypedTerm cData34158 cData4 :=
  (.mul cData34179 cData34178)

def cData34181 : TypedTerm cData34158 cData4 :=
  (.inv cData34180)

def cData34182 : TypedTerm cData34158 cData4 :=
  (.ite cData34161 cData34176 cData34181)

def cData34183 : TypedTerm cData34158 cData4 :=
  (.mul cData34160 cData34182)

def cData34184 : TypedTerm cData32703 cData4 :=
  (.sum cData34157 cData34183)

def cData34185 : TypedTerm cData32702 cData6 :=
  (.lam cData34184)

def cData34186 : TypedFormula cData32702 :=
  (.eq cData34156 cData34185)

def cData34187 : TypedTerm cData32702 cData5 :=
  (.fst cData34153)

def cData34188 : TypedTerm cData32702 cData4 :=
  (.fst cData34187)

def cData34189 : TypedTerm cData32702 cData4 :=
  (.star cData34188)

def cData34190 : TypedTerm cData32702 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData34191 : TypedTerm cData32702 cData4 :=
  (.fst cData34190)

def cData34192 : TypedTerm cData32702 cData4 :=
  (.mul cData34189 cData34191)

def cData34193 : TypedTerm cData32702 cData4 :=
  (.snd cData34187)

def cData34194 : TypedTerm cData32702 cData4 :=
  (.star cData34193)

def cData34195 : TypedTerm cData32702 cData4 :=
  (.snd cData34190)

def cData34196 : TypedTerm cData32702 cData4 :=
  (.mul cData34194 cData34195)

def cData34197 : TypedTerm cData32702 cData4 :=
  (.add cData34192 cData34196)

def cData34198 : TypedTerm cData32702 cData4 :=
  .zero

def cData34199 : TypedFormula cData32702 :=
  (.eq cData34197 cData34198)

def cData34200 : TypedTerm cData32702 cData4 :=
  (.mul cData34188 cData34195)

def cData34201 : TypedTerm cData32702 cData4 :=
  (.mul cData34193 cData34191)

def cData34202 : TypedTerm cData32702 cData4 :=
  (.neg cData34201)

def cData34203 : TypedTerm cData32702 cData4 :=
  (.add cData34200 cData34202)

def cData34204 : TypedTerm cData32702 cData4 :=
  (.fst cData34152)

def cData34205 : TypedFormula cData32702 :=
  (.eq cData34203 cData34204)

def cData34206 : TypedFormula cData32702 :=
  (.conj cData34199 cData34205)

def cData34207 : TypedTerm cData32702 cData7 :=
  (.fst cData34151)

def cData34208 : TypedTerm cData32704 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData34209 : TypedTerm cData32704 cData4 :=
  (.mul cData32708 cData32752)

def cData34210 : TypedTerm cData32704 cData4 :=
  (.mul cData32726 cData32755)

def cData34211 : TypedTerm cData32704 cData4 :=
  (.add cData34209 cData34210)

def cData34212 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData34211)

def cData34213 : TypedTerm cData32704 cData4 :=
  (.mul cData34212 cData34212)

def cData34214 : TypedTerm cData32704 cData4 :=
  (.mul cData34213 cData34212)

def cData34215 : TypedTerm cData32704 cData4 :=
  (.neg cData34211)

def cData34216 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData34215)

def cData34217 : TypedTerm cData32704 cData4 :=
  (.mul cData34216 cData34216)

def cData34218 : TypedTerm cData32704 cData4 :=
  (.mul cData34217 cData34216)

def cData34219 : TypedTerm cData32704 cData4 :=
  (.inv cData34218)

def cData34220 : TypedTerm cData32704 cData4 :=
  (.ite cData34208 cData34214 cData34219)

def cData34221 : TypedTerm cData32703 cData6 :=
  (.lam cData34220)

def cData34222 : TypedTerm cData32702 cData7 :=
  (.lam cData34221)

def cData34223 : TypedFormula cData32702 :=
  (.eq cData34207 cData34222)

def cData34224 : TypedTerm cData32702 cData4 :=
  (.star cData34204)

def cData34225 : TypedTerm cData32702 cData4 :=
  (.mul cData34224 cData34204)

def cData34226 : TypedTerm cData32702 cData4 :=
  .one

def cData34227 : TypedFormula cData32702 :=
  (.eq cData34225 cData34226)

def cData34228 : TypedTerm cData32702 cData4 :=
  (.mul cData34189 cData34188)

def cData34229 : TypedTerm cData32702 cData4 :=
  (.mul cData34194 cData34193)

def cData34230 : TypedTerm cData32702 cData4 :=
  (.add cData34228 cData34229)

def cData34231 : TypedFormula cData32702 :=
  (.eq cData34230 cData34226)

def cData34232 : TypedFormula cData32702 :=
  (.conj cData34227 cData34231)

def cData34233 : TypedFormula cData32702 :=
  (.conj cData34223 cData34232)

def cData34234 : List Ty :=
  [cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34235 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34236 : TypedTerm cData34235 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData34237 : TypedTerm cData34235 cData11 :=
  (.snd cData34236)

def cData34238 : TypedTerm cData34235 cData10 :=
  (.snd cData34237)

def cData34239 : TypedTerm cData34235 cData9 :=
  (.snd cData34238)

def cData34240 : TypedTerm cData34235 cData8 :=
  (.bound (.succ .zero))

def cData34241 : TypedTerm cData34235 cData6 :=
  (.app cData34239 cData34240)

def cData34242 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34243 : TypedTerm cData34242 cData16 :=
  (.bound (.succ .zero))

def cData34244 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34245 : TypedTerm cData34244 cData15 :=
  (.bound .zero)

def cData34246 : TypedTerm cData34244 cData4 :=
  (.fst cData34245)

def cData34247 : TypedTerm cData34244 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData34248 : TypedTerm cData34244 cData4 :=
  .one

def cData34249 : TypedTerm cData34244 cData5 :=
  (.bound (.succ .zero))

def cData34250 : TypedTerm cData34244 cData4 :=
  (.fst cData34249)

def cData34251 : TypedTerm cData34244 cData5 :=
  (.snd cData34245)

def cData34252 : TypedTerm cData34244 cData4 :=
  (.fst cData34251)

def cData34253 : TypedTerm cData34244 cData4 :=
  (.star cData34252)

def cData34254 : TypedTerm cData34244 cData4 :=
  (.mul cData34250 cData34253)

def cData34255 : TypedTerm cData34244 cData4 :=
  (.snd cData34249)

def cData34256 : TypedTerm cData34244 cData4 :=
  (.snd cData34251)

def cData34257 : TypedTerm cData34244 cData4 :=
  (.star cData34256)

def cData34258 : TypedTerm cData34244 cData4 :=
  (.mul cData34255 cData34257)

def cData34259 : TypedTerm cData34244 cData4 :=
  (.add cData34254 cData34258)

def cData34260 : TypedTerm cData34244 cData4 :=
  (.add cData34248 cData34259)

def cData34261 : TypedTerm cData34244 cData4 :=
  (.mul cData34260 cData34260)

def cData34262 : TypedTerm cData34244 cData4 :=
  (.mul cData34261 cData34260)

def cData34263 : TypedTerm cData34244 cData4 :=
  (.neg cData34259)

def cData34264 : TypedTerm cData34244 cData4 :=
  (.add cData34248 cData34263)

def cData34265 : TypedTerm cData34244 cData4 :=
  (.mul cData34264 cData34264)

def cData34266 : TypedTerm cData34244 cData4 :=
  (.mul cData34265 cData34264)

def cData34267 : TypedTerm cData34244 cData4 :=
  (.inv cData34266)

def cData34268 : TypedTerm cData34244 cData4 :=
  (.ite cData34247 cData34262 cData34267)

def cData34269 : TypedTerm cData34244 cData4 :=
  (.mul cData34246 cData34268)

def cData34270 : TypedTerm cData34242 cData4 :=
  (.sum cData34243 cData34269)

def cData34271 : TypedTerm cData34235 cData6 :=
  (.lam cData34270)

def cData34272 : TypedFormula cData34235 :=
  (.eq cData34241 cData34271)

def cData34273 : TypedFormula cData34234 :=
  (.ex cData16 cData34272)

def cData34274 : TypedFormula cData32702 :=
  (.all cData8 cData34273)

def cData34275 : TypedTerm cData34235 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34276 : TypedTerm cData34235 cData12 :=
  (.snd cData34275)

def cData34277 : TypedTerm cData34235 cData11 :=
  (.snd cData34276)

def cData34278 : TypedTerm cData34235 cData10 :=
  (.snd cData34277)

def cData34279 : TypedTerm cData34235 cData9 :=
  (.snd cData34278)

def cData34280 : TypedTerm cData34235 cData6 :=
  (.app cData34279 cData34240)

def cData34281 : TypedTerm cData34244 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData34282 : TypedTerm cData34244 cData4 :=
  (.ite cData34281 cData34262 cData34267)

def cData34283 : TypedTerm cData34244 cData4 :=
  (.mul cData34246 cData34282)

def cData34284 : TypedTerm cData34242 cData4 :=
  (.sum cData34243 cData34283)

def cData34285 : TypedTerm cData34235 cData6 :=
  (.lam cData34284)

def cData34286 : TypedFormula cData34235 :=
  (.eq cData34280 cData34285)

def cData34287 : TypedFormula cData34234 :=
  (.ex cData16 cData34286)

def cData34288 : TypedFormula cData32702 :=
  (.all cData8 cData34287)

def cData34289 : TypedTerm cData32702 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34290 : TypedTerm cData32702 cData7 :=
  (.fst cData34289)

def cData34291 : TypedTerm cData32704 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData34292 : TypedTerm cData32704 cData4 :=
  (.ite cData34291 cData34214 cData34219)

def cData34293 : TypedTerm cData32703 cData6 :=
  (.lam cData34292)

def cData34294 : TypedTerm cData32702 cData7 :=
  (.lam cData34293)

def cData34295 : TypedFormula cData32702 :=
  (.eq cData34290 cData34294)

def cData34296 : TypedTerm cData32702 cData11 :=
  (.snd cData34289)

def cData34297 : TypedTerm cData32702 cData4 :=
  (.fst cData34296)

def cData34298 : TypedTerm cData32702 cData4 :=
  (.star cData34297)

def cData34299 : TypedTerm cData32702 cData4 :=
  (.mul cData34298 cData34297)

def cData34300 : TypedFormula cData32702 :=
  (.eq cData34299 cData34226)

def cData34301 : TypedTerm cData32702 cData10 :=
  (.snd cData34296)

def cData34302 : TypedTerm cData32702 cData5 :=
  (.fst cData34301)

def cData34303 : TypedTerm cData32702 cData4 :=
  (.fst cData34302)

def cData34304 : TypedTerm cData32702 cData4 :=
  (.star cData34303)

def cData34305 : TypedTerm cData32702 cData4 :=
  (.mul cData34304 cData34303)

def cData34306 : TypedTerm cData32702 cData4 :=
  (.snd cData34302)

def cData34307 : TypedTerm cData32702 cData4 :=
  (.star cData34306)

def cData34308 : TypedTerm cData32702 cData4 :=
  (.mul cData34307 cData34306)

def cData34309 : TypedTerm cData32702 cData4 :=
  (.add cData34305 cData34308)

def cData34310 : TypedFormula cData32702 :=
  (.eq cData34309 cData34226)

def cData34311 : TypedFormula cData32702 :=
  (.conj cData34300 cData34310)

def cData34312 : TypedFormula cData32702 :=
  (.conj cData34295 cData34311)

def cData34313 : TypedTerm cData32703 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData34314 : TypedTerm cData32703 cData11 :=
  (.snd cData34313)

def cData34315 : TypedTerm cData32703 cData10 :=
  (.snd cData34314)

def cData34316 : TypedTerm cData32703 cData5 :=
  (.fst cData34315)

def cData34317 : TypedTerm cData32703 cData4 :=
  (.fst cData34316)

def cData34318 : TypedTerm cData32703 cData4 :=
  (.star cData34317)

def cData34319 : TypedTerm cData32703 cData5 :=
  (.bound .zero)

def cData34320 : TypedTerm cData32703 cData4 :=
  (.fst cData34319)

def cData34321 : TypedTerm cData32703 cData4 :=
  (.mul cData34318 cData34320)

def cData34322 : TypedTerm cData32703 cData4 :=
  (.snd cData34316)

def cData34323 : TypedTerm cData32703 cData4 :=
  (.star cData34322)

def cData34324 : TypedTerm cData32703 cData4 :=
  (.snd cData34319)

def cData34325 : TypedTerm cData32703 cData4 :=
  (.mul cData34323 cData34324)

def cData34326 : TypedTerm cData32703 cData4 :=
  (.add cData34321 cData34325)

def cData34327 : TypedTerm cData32703 cData4 :=
  .zero

def cData34328 : TypedFormula cData32703 :=
  (.eq cData34326 cData34327)

def cData34329 : TypedTerm cData32703 cData4 :=
  (.mul cData34317 cData34324)

def cData34330 : TypedTerm cData32703 cData4 :=
  (.mul cData34322 cData34320)

def cData34331 : TypedTerm cData32703 cData4 :=
  (.neg cData34330)

def cData34332 : TypedTerm cData32703 cData4 :=
  (.add cData34329 cData34331)

def cData34333 : TypedTerm cData32703 cData4 :=
  (.fst cData34314)

def cData34334 : TypedFormula cData32703 :=
  (.eq cData34332 cData34333)

def cData34335 : TypedFormula cData32703 :=
  (.conj cData34328 cData34334)

def cData34336 : TypedTerm cData32703 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData34337 : TypedTerm cData32703 cData7 :=
  (.fst cData34336)

def cData34338 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34339 : TypedTerm cData34338 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData34340 : TypedTerm cData34338 cData7 :=
  (.fst cData34339)

def cData34341 : TypedTerm cData34338 cData11 :=
  (.snd cData34339)

def cData34342 : TypedTerm cData34338 cData10 :=
  (.snd cData34341)

def cData34343 : TypedTerm cData34338 cData5 :=
  (.fst cData34342)

def cData34344 : TypedTerm cData34338 cData4 :=
  (.fst cData34343)

def cData34345 : TypedTerm cData34338 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData34346 : TypedTerm cData34338 cData4 :=
  (.fst cData34345)

def cData34347 : TypedTerm cData34338 cData4 :=
  (.star cData34346)

def cData34348 : TypedTerm cData34338 cData4 :=
  (.mul cData34344 cData34347)

def cData34349 : TypedTerm cData34338 cData4 :=
  (.star cData34344)

def cData34350 : TypedTerm cData34338 cData4 :=
  (.mul cData34346 cData34349)

def cData34351 : TypedTerm cData34338 cData4 :=
  (.neg cData34350)

def cData34352 : TypedTerm cData34338 cData4 :=
  (.add cData34348 cData34351)

def cData34353 : TypedTerm cData34338 cData4 :=
  (.snd cData34343)

def cData34354 : TypedTerm cData34338 cData4 :=
  (.snd cData34345)

def cData34355 : TypedTerm cData34338 cData4 :=
  (.star cData34354)

def cData34356 : TypedTerm cData34338 cData4 :=
  (.mul cData34353 cData34355)

def cData34357 : TypedTerm cData34338 cData4 :=
  (.star cData34353)

def cData34358 : TypedTerm cData34338 cData4 :=
  (.mul cData34354 cData34357)

def cData34359 : TypedTerm cData34338 cData4 :=
  (.neg cData34358)

def cData34360 : TypedTerm cData34338 cData4 :=
  (.add cData34356 cData34359)

def cData34361 : TypedTerm cData34338 cData4 :=
  (.add cData34352 cData34360)

def cData34362 : TypedTerm cData34338 cData4 :=
  (.add cData34352 cData34361)

def cData34363 : TypedTerm cData34338 cData5 :=
  (.bound (.succ .zero))

def cData34364 : TypedTerm cData34338 cData4 :=
  (.fst cData34363)

def cData34365 : TypedTerm cData34338 cData4 :=
  (.mul cData34362 cData34364)

def cData34366 : TypedTerm cData34338 cData4 :=
  (.mul cData34344 cData34355)

def cData34367 : TypedTerm cData34338 cData4 :=
  (.mul cData34346 cData34357)

def cData34368 : TypedTerm cData34338 cData4 :=
  (.neg cData34367)

def cData34369 : TypedTerm cData34338 cData4 :=
  (.add cData34366 cData34368)

def cData34370 : TypedTerm cData34338 cData4 :=
  (.snd cData34363)

def cData34371 : TypedTerm cData34338 cData4 :=
  (.mul cData34369 cData34370)

def cData34372 : TypedTerm cData34338 cData4 :=
  (.add cData34365 cData34371)

def cData34373 : TypedTerm cData34338 cData4 :=
  (.mul cData34353 cData34347)

def cData34374 : TypedTerm cData34338 cData4 :=
  (.mul cData34354 cData34349)

def cData34375 : TypedTerm cData34338 cData4 :=
  (.neg cData34374)

def cData34376 : TypedTerm cData34338 cData4 :=
  (.add cData34373 cData34375)

def cData34377 : TypedTerm cData34338 cData4 :=
  (.mul cData34376 cData34364)

def cData34378 : TypedTerm cData34338 cData4 :=
  (.add cData34360 cData34361)

def cData34379 : TypedTerm cData34338 cData4 :=
  (.mul cData34378 cData34370)

def cData34380 : TypedTerm cData34338 cData4 :=
  (.add cData34377 cData34379)

def cData34381 : TypedTerm cData34338 cData5 :=
  (.pair cData34372 cData34380)

def cData34382 : TypedTerm cData34338 cData6 :=
  (.app cData34340 cData34381)

def cData34383 : TypedTerm cData34338 cData5 :=
  (.bound .zero)

def cData34384 : TypedTerm cData34338 cData4 :=
  (.fst cData34383)

def cData34385 : TypedTerm cData34338 cData4 :=
  (.mul cData34362 cData34384)

def cData34386 : TypedTerm cData34338 cData4 :=
  (.snd cData34383)

def cData34387 : TypedTerm cData34338 cData4 :=
  (.mul cData34369 cData34386)

def cData34388 : TypedTerm cData34338 cData4 :=
  (.add cData34385 cData34387)

def cData34389 : TypedTerm cData34338 cData4 :=
  (.mul cData34376 cData34384)

def cData34390 : TypedTerm cData34338 cData4 :=
  (.mul cData34378 cData34386)

def cData34391 : TypedTerm cData34338 cData4 :=
  (.add cData34389 cData34390)

def cData34392 : TypedTerm cData34338 cData5 :=
  (.pair cData34388 cData34391)

def cData34393 : TypedTerm cData34338 cData4 :=
  (.app cData34382 cData34392)

def cData34394 : TypedTerm cData32704 cData6 :=
  (.lam cData34393)

def cData34395 : TypedTerm cData32703 cData7 :=
  (.lam cData34394)

def cData34396 : TypedFormula cData32703 :=
  (.eq cData34337 cData34395)

def cData34397 : TypedTerm cData32703 cData12 :=
  (.snd cData34336)

def cData34398 : TypedTerm cData32703 cData7 :=
  (.fst cData34397)

def cData34399 : TypedFormula cData32703 :=
  (.eq cData34398 cData34337)

def cData34400 : TypedTerm cData32703 cData11 :=
  (.snd cData34397)

def cData34401 : TypedTerm cData32703 cData4 :=
  (.fst cData34400)

def cData34402 : TypedFormula cData32703 :=
  (.eq cData34401 cData34333)

def cData34403 : TypedTerm cData32703 cData10 :=
  (.snd cData34400)

def cData34404 : TypedTerm cData32703 cData5 :=
  (.fst cData34403)

def cData34405 : TypedTerm cData32703 cData4 :=
  (.star cData34320)

def cData34406 : TypedTerm cData32703 cData4 :=
  (.mul cData34317 cData34405)

def cData34407 : TypedTerm cData32703 cData4 :=
  (.mul cData34320 cData34318)

def cData34408 : TypedTerm cData32703 cData4 :=
  (.neg cData34407)

def cData34409 : TypedTerm cData32703 cData4 :=
  (.add cData34406 cData34408)

def cData34410 : TypedTerm cData32703 cData4 :=
  (.star cData34324)

def cData34411 : TypedTerm cData32703 cData4 :=
  (.mul cData34322 cData34410)

def cData34412 : TypedTerm cData32703 cData4 :=
  (.mul cData34324 cData34323)

def cData34413 : TypedTerm cData32703 cData4 :=
  (.neg cData34412)

def cData34414 : TypedTerm cData32703 cData4 :=
  (.add cData34411 cData34413)

def cData34415 : TypedTerm cData32703 cData4 :=
  (.add cData34409 cData34414)

def cData34416 : TypedTerm cData32703 cData4 :=
  (.add cData34409 cData34415)

def cData34417 : TypedTerm cData32703 cData4 :=
  (.mul cData34416 cData34317)

def cData34418 : TypedTerm cData32703 cData4 :=
  (.mul cData34317 cData34410)

def cData34419 : TypedTerm cData32703 cData4 :=
  (.mul cData34320 cData34323)

def cData34420 : TypedTerm cData32703 cData4 :=
  (.neg cData34419)

def cData34421 : TypedTerm cData32703 cData4 :=
  (.add cData34418 cData34420)

def cData34422 : TypedTerm cData32703 cData4 :=
  (.mul cData34421 cData34322)

def cData34423 : TypedTerm cData32703 cData4 :=
  (.add cData34417 cData34422)

def cData34424 : TypedTerm cData32703 cData4 :=
  (.mul cData34322 cData34405)

def cData34425 : TypedTerm cData32703 cData4 :=
  (.mul cData34324 cData34318)

def cData34426 : TypedTerm cData32703 cData4 :=
  (.neg cData34425)

def cData34427 : TypedTerm cData32703 cData4 :=
  (.add cData34424 cData34426)

def cData34428 : TypedTerm cData32703 cData4 :=
  (.mul cData34427 cData34317)

def cData34429 : TypedTerm cData32703 cData4 :=
  (.add cData34414 cData34415)

def cData34430 : TypedTerm cData32703 cData4 :=
  (.mul cData34429 cData34322)

def cData34431 : TypedTerm cData32703 cData4 :=
  (.add cData34428 cData34430)

def cData34432 : TypedTerm cData32703 cData5 :=
  (.pair cData34423 cData34431)

def cData34433 : TypedFormula cData32703 :=
  (.eq cData34404 cData34432)

def cData34434 : List Ty :=
  [cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34435 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34436 : TypedTerm cData34435 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData34437 : TypedTerm cData34435 cData11 :=
  (.snd cData34436)

def cData34438 : TypedTerm cData34435 cData10 :=
  (.snd cData34437)

def cData34439 : TypedTerm cData34435 cData9 :=
  (.snd cData34438)

def cData34440 : TypedTerm cData34435 cData8 :=
  (.bound (.succ .zero))

def cData34441 : TypedTerm cData34435 cData6 :=
  (.app cData34439 cData34440)

def cData34442 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34443 : TypedTerm cData34442 cData16 :=
  (.bound (.succ .zero))

def cData34444 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34445 : TypedTerm cData34444 cData15 :=
  (.bound .zero)

def cData34446 : TypedTerm cData34444 cData4 :=
  (.fst cData34445)

def cData34447 : TypedTerm cData34444 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))

def cData34448 : TypedTerm cData34444 cData4 :=
  .one

def cData34449 : TypedTerm cData34444 cData5 :=
  (.bound (.succ .zero))

def cData34450 : TypedTerm cData34444 cData4 :=
  (.fst cData34449)

def cData34451 : TypedTerm cData34444 cData5 :=
  (.snd cData34445)

def cData34452 : TypedTerm cData34444 cData4 :=
  (.fst cData34451)

def cData34453 : TypedTerm cData34444 cData4 :=
  (.star cData34452)

def cData34454 : TypedTerm cData34444 cData4 :=
  (.mul cData34450 cData34453)

def cData34455 : TypedTerm cData34444 cData4 :=
  (.snd cData34449)

def cData34456 : TypedTerm cData34444 cData4 :=
  (.snd cData34451)

def cData34457 : TypedTerm cData34444 cData4 :=
  (.star cData34456)

def cData34458 : TypedTerm cData34444 cData4 :=
  (.mul cData34455 cData34457)

def cData34459 : TypedTerm cData34444 cData4 :=
  (.add cData34454 cData34458)

def cData34460 : TypedTerm cData34444 cData4 :=
  (.add cData34448 cData34459)

def cData34461 : TypedTerm cData34444 cData4 :=
  (.mul cData34460 cData34460)

def cData34462 : TypedTerm cData34444 cData4 :=
  (.mul cData34461 cData34460)

def cData34463 : TypedTerm cData34444 cData4 :=
  (.neg cData34459)

def cData34464 : TypedTerm cData34444 cData4 :=
  (.add cData34448 cData34463)

def cData34465 : TypedTerm cData34444 cData4 :=
  (.mul cData34464 cData34464)

def cData34466 : TypedTerm cData34444 cData4 :=
  (.mul cData34465 cData34464)

def cData34467 : TypedTerm cData34444 cData4 :=
  (.inv cData34466)

def cData34468 : TypedTerm cData34444 cData4 :=
  (.ite cData34447 cData34462 cData34467)

def cData34469 : TypedTerm cData34444 cData4 :=
  (.mul cData34446 cData34468)

def cData34470 : TypedTerm cData34442 cData4 :=
  (.sum cData34443 cData34469)

def cData34471 : TypedTerm cData34435 cData6 :=
  (.lam cData34470)

def cData34472 : TypedFormula cData34435 :=
  (.eq cData34441 cData34471)

def cData34473 : TypedTerm cData34435 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData34474 : TypedTerm cData34435 cData12 :=
  (.snd cData34473)

def cData34475 : TypedTerm cData34435 cData11 :=
  (.snd cData34474)

def cData34476 : TypedTerm cData34435 cData10 :=
  (.snd cData34475)

def cData34477 : TypedTerm cData34435 cData9 :=
  (.snd cData34476)

def cData34478 : TypedTerm cData34435 cData6 :=
  (.app cData34477 cData34440)

def cData34479 : TypedTerm cData34444 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData34480 : TypedTerm cData34444 cData11 :=
  (.snd cData34479)

def cData34481 : TypedTerm cData34444 cData10 :=
  (.snd cData34480)

def cData34482 : TypedTerm cData34444 cData5 :=
  (.fst cData34481)

def cData34483 : TypedTerm cData34444 cData4 :=
  (.fst cData34482)

def cData34484 : TypedTerm cData34444 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData34485 : TypedTerm cData34444 cData4 :=
  (.fst cData34484)

def cData34486 : TypedTerm cData34444 cData4 :=
  (.star cData34485)

def cData34487 : TypedTerm cData34444 cData4 :=
  (.mul cData34483 cData34486)

def cData34488 : TypedTerm cData34444 cData4 :=
  (.star cData34483)

def cData34489 : TypedTerm cData34444 cData4 :=
  (.mul cData34485 cData34488)

def cData34490 : TypedTerm cData34444 cData4 :=
  (.neg cData34489)

def cData34491 : TypedTerm cData34444 cData4 :=
  (.add cData34487 cData34490)

def cData34492 : TypedTerm cData34444 cData4 :=
  (.snd cData34482)

def cData34493 : TypedTerm cData34444 cData4 :=
  (.snd cData34484)

def cData34494 : TypedTerm cData34444 cData4 :=
  (.star cData34493)

def cData34495 : TypedTerm cData34444 cData4 :=
  (.mul cData34492 cData34494)

def cData34496 : TypedTerm cData34444 cData4 :=
  (.star cData34492)

def cData34497 : TypedTerm cData34444 cData4 :=
  (.mul cData34493 cData34496)

def cData34498 : TypedTerm cData34444 cData4 :=
  (.neg cData34497)

def cData34499 : TypedTerm cData34444 cData4 :=
  (.add cData34495 cData34498)

def cData34500 : TypedTerm cData34444 cData4 :=
  (.add cData34491 cData34499)

def cData34501 : TypedTerm cData34444 cData4 :=
  (.add cData34491 cData34500)

def cData34502 : TypedTerm cData34444 cData4 :=
  (.mul cData34501 cData34452)

def cData34503 : TypedTerm cData34444 cData4 :=
  (.mul cData34483 cData34494)

def cData34504 : TypedTerm cData34444 cData4 :=
  (.mul cData34485 cData34496)

def cData34505 : TypedTerm cData34444 cData4 :=
  (.neg cData34504)

def cData34506 : TypedTerm cData34444 cData4 :=
  (.add cData34503 cData34505)

def cData34507 : TypedTerm cData34444 cData4 :=
  (.mul cData34506 cData34456)

def cData34508 : TypedTerm cData34444 cData4 :=
  (.add cData34502 cData34507)

def cData34509 : TypedTerm cData34444 cData4 :=
  (.mul cData34492 cData34486)

def cData34510 : TypedTerm cData34444 cData4 :=
  (.mul cData34493 cData34488)

def cData34511 : TypedTerm cData34444 cData4 :=
  (.neg cData34510)

def cData34512 : TypedTerm cData34444 cData4 :=
  (.add cData34509 cData34511)

def cData34513 : TypedTerm cData34444 cData4 :=
  (.mul cData34512 cData34452)

def cData34514 : TypedTerm cData34444 cData4 :=
  (.add cData34499 cData34500)

def cData34515 : TypedTerm cData34444 cData4 :=
  (.mul cData34514 cData34456)

def cData34516 : TypedTerm cData34444 cData4 :=
  (.add cData34513 cData34515)

def cData34517 : TypedTerm cData34444 cData5 :=
  (.pair cData34508 cData34516)

def cData34518 : TypedTerm cData34444 cData4 :=
  (.fst cData34517)

def cData34519 : TypedTerm cData34444 cData4 :=
  (.star cData34518)

def cData34520 : TypedTerm cData34444 cData4 :=
  (.mul cData34450 cData34519)

def cData34521 : TypedTerm cData34444 cData4 :=
  (.snd cData34517)

def cData34522 : TypedTerm cData34444 cData4 :=
  (.star cData34521)

def cData34523 : TypedTerm cData34444 cData4 :=
  (.mul cData34455 cData34522)

def cData34524 : TypedTerm cData34444 cData4 :=
  (.add cData34520 cData34523)

def cData34525 : TypedTerm cData34444 cData4 :=
  (.add cData34448 cData34524)

def cData34526 : TypedTerm cData34444 cData4 :=
  (.mul cData34525 cData34525)

def cData34527 : TypedTerm cData34444 cData4 :=
  (.mul cData34526 cData34525)

def cData34528 : TypedTerm cData34444 cData4 :=
  (.neg cData34524)

def cData34529 : TypedTerm cData34444 cData4 :=
  (.add cData34448 cData34528)

def cData34530 : TypedTerm cData34444 cData4 :=
  (.mul cData34529 cData34529)

def cData34531 : TypedTerm cData34444 cData4 :=
  (.mul cData34530 cData34529)

def cData34532 : TypedTerm cData34444 cData4 :=
  (.inv cData34531)

def cData34533 : TypedTerm cData34444 cData4 :=
  (.ite cData34447 cData34527 cData34532)

def cData34534 : TypedTerm cData34444 cData4 :=
  (.mul cData34446 cData34533)

def cData34535 : TypedTerm cData34442 cData4 :=
  (.sum cData34443 cData34534)

def cData34536 : TypedTerm cData34435 cData6 :=
  (.lam cData34535)

def cData34537 : TypedFormula cData34435 :=
  (.eq cData34478 cData34536)

def cData34538 : TypedFormula cData34435 :=
  (.imp cData34472 cData34537)

def cData34539 : TypedFormula cData34434 :=
  (.all cData16 cData34538)

def cData34540 : TypedFormula cData32703 :=
  (.all cData8 cData34539)

def cData34541 : TypedFormula cData32703 :=
  (.conj cData34433 cData34540)

def cData34542 : TypedFormula cData32703 :=
  (.conj cData34402 cData34541)

def cData34543 : TypedFormula cData32703 :=
  (.conj cData34399 cData34542)

def cData34544 : TypedFormula cData32703 :=
  (.conj cData34396 cData34543)

def cData34545 : TypedFormula cData32703 :=
  (.conj cData34335 cData34544)

def cData34546 : TypedFormula cData32702 :=
  (.ex cData5 cData34545)

def cData34547 : TypedFormula cData32702 :=
  (.conj cData34312 cData34546)

def cData34548 : TypedFormula cData32702 :=
  (.conj cData34288 cData34547)

def cData34549 : TypedTerm cData32702 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData34550 : TypedTerm cData32702 cData4 :=
  (.fst cData34549)

def cData34551 : TypedTerm cData32702 cData4 :=
  (.mul cData34304 cData34550)

def cData34552 : TypedTerm cData32702 cData4 :=
  (.snd cData34549)

def cData34553 : TypedTerm cData32702 cData4 :=
  (.mul cData34307 cData34552)

def cData34554 : TypedTerm cData32702 cData4 :=
  (.add cData34551 cData34553)

def cData34555 : TypedFormula cData32702 :=
  (.eq cData34554 cData34198)

def cData34556 : TypedTerm cData32702 cData4 :=
  (.mul cData34303 cData34552)

def cData34557 : TypedTerm cData32702 cData4 :=
  (.mul cData34306 cData34550)

def cData34558 : TypedTerm cData32702 cData4 :=
  (.neg cData34557)

def cData34559 : TypedTerm cData32702 cData4 :=
  (.add cData34556 cData34558)

def cData34560 : TypedFormula cData32702 :=
  (.eq cData34559 cData34297)

def cData34561 : TypedFormula cData32702 :=
  (.conj cData34555 cData34560)

def cData34562 : TypedTerm cData32703 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34563 : TypedFormula cData32703 :=
  (.eq cData34319 cData34562)

def cData34564 : TypedFormula cData32703 :=
  (.imp cData34335 cData34563)

def cData34565 : TypedFormula cData32702 :=
  (.all cData5 cData34564)

def cData34566 : TypedFormula cData32702 :=
  (.conj cData34561 cData34565)

def cData34567 : TypedTerm cData34235 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData34568 : TypedTerm cData34235 cData11 :=
  (.snd cData34567)

def cData34569 : TypedTerm cData34235 cData10 :=
  (.snd cData34568)

def cData34570 : TypedTerm cData34235 cData9 :=
  (.snd cData34569)

def cData34571 : TypedTerm cData34235 cData6 :=
  (.app cData34570 cData34240)

def cData34572 : TypedFormula cData34235 :=
  (.eq cData34571 cData34285)

def cData34573 : TypedFormula cData34234 :=
  (.ex cData16 cData34572)

def cData34574 : TypedFormula cData32702 :=
  (.all cData8 cData34573)

def cData34575 : TypedFormula cData32702 :=
  (.conj cData34574 cData34312)

def cData34576 : List (TypedFormula cData32702) :=
  [cData34186, cData34206, cData34233, cData34274, cData34548, cData34566, cData34575]

def cData34577 : TypedTerm cData32703 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData34578 : TypedTerm cData32703 cData11 :=
  (.snd cData34577)

def cData34579 : TypedTerm cData32703 cData10 :=
  (.snd cData34578)

def cData34580 : TypedTerm cData32703 cData9 :=
  (.snd cData34579)

def cData34581 : TypedTerm cData32703 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData34582 : TypedTerm cData32703 cData6 :=
  (.app cData34580 cData34581)

def cData34583 : TypedTerm cData32704 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData34584 : List Ty :=
  [cData15, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34585 : TypedTerm cData34584 cData15 :=
  (.bound .zero)

def cData34586 : TypedTerm cData34584 cData4 :=
  (.fst cData34585)

def cData34587 : TypedTerm cData34584 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34588 : TypedTerm cData34584 cData4 :=
  .one

def cData34589 : TypedTerm cData34584 cData5 :=
  (.bound (.succ .zero))

def cData34590 : TypedTerm cData34584 cData4 :=
  (.fst cData34589)

def cData34591 : TypedTerm cData34584 cData5 :=
  (.snd cData34585)

def cData34592 : TypedTerm cData34584 cData4 :=
  (.fst cData34591)

def cData34593 : TypedTerm cData34584 cData4 :=
  (.star cData34592)

def cData34594 : TypedTerm cData34584 cData4 :=
  (.mul cData34590 cData34593)

def cData34595 : TypedTerm cData34584 cData4 :=
  (.snd cData34589)

def cData34596 : TypedTerm cData34584 cData4 :=
  (.snd cData34591)

def cData34597 : TypedTerm cData34584 cData4 :=
  (.star cData34596)

def cData34598 : TypedTerm cData34584 cData4 :=
  (.mul cData34595 cData34597)

def cData34599 : TypedTerm cData34584 cData4 :=
  (.add cData34594 cData34598)

def cData34600 : TypedTerm cData34584 cData4 :=
  (.add cData34588 cData34599)

def cData34601 : TypedTerm cData34584 cData4 :=
  (.mul cData34600 cData34600)

def cData34602 : TypedTerm cData34584 cData4 :=
  (.mul cData34601 cData34600)

def cData34603 : TypedTerm cData34584 cData4 :=
  (.neg cData34599)

def cData34604 : TypedTerm cData34584 cData4 :=
  (.add cData34588 cData34603)

def cData34605 : TypedTerm cData34584 cData4 :=
  (.mul cData34604 cData34604)

def cData34606 : TypedTerm cData34584 cData4 :=
  (.mul cData34605 cData34604)

def cData34607 : TypedTerm cData34584 cData4 :=
  (.inv cData34606)

def cData34608 : TypedTerm cData34584 cData4 :=
  (.ite cData34587 cData34602 cData34607)

def cData34609 : TypedTerm cData34584 cData4 :=
  (.mul cData34586 cData34608)

def cData34610 : TypedTerm cData32704 cData4 :=
  (.sum cData34583 cData34609)

def cData34611 : TypedTerm cData32703 cData6 :=
  (.lam cData34610)

def cData34612 : TypedFormula cData32703 :=
  (.eq cData34582 cData34611)

def cData34613 : TypedTerm cData32703 cData5 :=
  (.fst cData34579)

def cData34614 : TypedTerm cData32703 cData4 :=
  (.fst cData34613)

def cData34615 : TypedTerm cData32703 cData4 :=
  (.star cData34614)

def cData34616 : TypedTerm cData32703 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData34617 : TypedTerm cData32703 cData4 :=
  (.fst cData34616)

def cData34618 : TypedTerm cData32703 cData4 :=
  (.mul cData34615 cData34617)

def cData34619 : TypedTerm cData32703 cData4 :=
  (.snd cData34613)

def cData34620 : TypedTerm cData32703 cData4 :=
  (.star cData34619)

def cData34621 : TypedTerm cData32703 cData4 :=
  (.snd cData34616)

def cData34622 : TypedTerm cData32703 cData4 :=
  (.mul cData34620 cData34621)

def cData34623 : TypedTerm cData32703 cData4 :=
  (.add cData34618 cData34622)

def cData34624 : TypedFormula cData32703 :=
  (.eq cData34623 cData34327)

def cData34625 : TypedTerm cData32703 cData4 :=
  (.mul cData34614 cData34621)

def cData34626 : TypedTerm cData32703 cData4 :=
  (.mul cData34619 cData34617)

def cData34627 : TypedTerm cData32703 cData4 :=
  (.neg cData34626)

def cData34628 : TypedTerm cData32703 cData4 :=
  (.add cData34625 cData34627)

def cData34629 : TypedTerm cData32703 cData4 :=
  (.fst cData34578)

def cData34630 : TypedFormula cData32703 :=
  (.eq cData34628 cData34629)

def cData34631 : TypedFormula cData32703 :=
  (.conj cData34624 cData34630)

def cData34632 : TypedTerm cData32703 cData7 :=
  (.fst cData34577)

def cData34633 : TypedTerm cData34338 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34634 : TypedTerm cData34338 cData4 :=
  .one

def cData34635 : TypedTerm cData34338 cData4 :=
  (.star cData34384)

def cData34636 : TypedTerm cData34338 cData4 :=
  (.mul cData34364 cData34635)

def cData34637 : TypedTerm cData34338 cData4 :=
  (.star cData34386)

def cData34638 : TypedTerm cData34338 cData4 :=
  (.mul cData34370 cData34637)

def cData34639 : TypedTerm cData34338 cData4 :=
  (.add cData34636 cData34638)

def cData34640 : TypedTerm cData34338 cData4 :=
  (.add cData34634 cData34639)

def cData34641 : TypedTerm cData34338 cData4 :=
  (.mul cData34640 cData34640)

def cData34642 : TypedTerm cData34338 cData4 :=
  (.mul cData34641 cData34640)

def cData34643 : TypedTerm cData34338 cData4 :=
  (.neg cData34639)

def cData34644 : TypedTerm cData34338 cData4 :=
  (.add cData34634 cData34643)

def cData34645 : TypedTerm cData34338 cData4 :=
  (.mul cData34644 cData34644)

def cData34646 : TypedTerm cData34338 cData4 :=
  (.mul cData34645 cData34644)

def cData34647 : TypedTerm cData34338 cData4 :=
  (.inv cData34646)

def cData34648 : TypedTerm cData34338 cData4 :=
  (.ite cData34633 cData34642 cData34647)

def cData34649 : TypedTerm cData32704 cData6 :=
  (.lam cData34648)

def cData34650 : TypedTerm cData32703 cData7 :=
  (.lam cData34649)

def cData34651 : TypedFormula cData32703 :=
  (.eq cData34632 cData34650)

def cData34652 : TypedTerm cData32703 cData4 :=
  (.star cData34629)

def cData34653 : TypedTerm cData32703 cData4 :=
  (.mul cData34652 cData34629)

def cData34654 : TypedTerm cData32703 cData4 :=
  .one

def cData34655 : TypedFormula cData32703 :=
  (.eq cData34653 cData34654)

def cData34656 : TypedTerm cData32703 cData4 :=
  (.mul cData34615 cData34614)

def cData34657 : TypedTerm cData32703 cData4 :=
  (.mul cData34620 cData34619)

def cData34658 : TypedTerm cData32703 cData4 :=
  (.add cData34656 cData34657)

def cData34659 : TypedFormula cData32703 :=
  (.eq cData34658 cData34654)

def cData34660 : TypedFormula cData32703 :=
  (.conj cData34655 cData34659)

def cData34661 : TypedFormula cData32703 :=
  (.conj cData34651 cData34660)

def cData34662 : TypedTerm cData34435 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData34663 : TypedTerm cData34435 cData11 :=
  (.snd cData34662)

def cData34664 : TypedTerm cData34435 cData10 :=
  (.snd cData34663)

def cData34665 : TypedTerm cData34435 cData9 :=
  (.snd cData34664)

def cData34666 : TypedTerm cData34435 cData6 :=
  (.app cData34665 cData34440)

def cData34667 : TypedTerm cData34444 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData34668 : TypedTerm cData34444 cData4 :=
  (.ite cData34667 cData34462 cData34467)

def cData34669 : TypedTerm cData34444 cData4 :=
  (.mul cData34446 cData34668)

def cData34670 : TypedTerm cData34442 cData4 :=
  (.sum cData34443 cData34669)

def cData34671 : TypedTerm cData34435 cData6 :=
  (.lam cData34670)

def cData34672 : TypedFormula cData34435 :=
  (.eq cData34666 cData34671)

def cData34673 : TypedFormula cData34434 :=
  (.ex cData16 cData34672)

def cData34674 : TypedFormula cData32703 :=
  (.all cData8 cData34673)

def cData34675 : TypedFormula cData34435 :=
  (.eq cData34478 cData34471)

def cData34676 : TypedFormula cData34434 :=
  (.ex cData16 cData34675)

def cData34677 : TypedFormula cData32703 :=
  (.all cData8 cData34676)

def cData34678 : TypedTerm cData32703 cData7 :=
  (.fst cData34313)

def cData34679 : TypedTerm cData34338 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData34680 : TypedTerm cData34338 cData4 :=
  (.ite cData34679 cData34642 cData34647)

def cData34681 : TypedTerm cData32704 cData6 :=
  (.lam cData34680)

def cData34682 : TypedTerm cData32703 cData7 :=
  (.lam cData34681)

def cData34683 : TypedFormula cData32703 :=
  (.eq cData34678 cData34682)

def cData34684 : TypedTerm cData32703 cData4 :=
  (.star cData34333)

def cData34685 : TypedTerm cData32703 cData4 :=
  (.mul cData34684 cData34333)

def cData34686 : TypedFormula cData32703 :=
  (.eq cData34685 cData34654)

def cData34687 : TypedTerm cData32703 cData4 :=
  (.mul cData34318 cData34317)

def cData34688 : TypedTerm cData32703 cData4 :=
  (.mul cData34323 cData34322)

def cData34689 : TypedTerm cData32703 cData4 :=
  (.add cData34687 cData34688)

def cData34690 : TypedFormula cData32703 :=
  (.eq cData34689 cData34654)

def cData34691 : TypedFormula cData32703 :=
  (.conj cData34686 cData34690)

def cData34692 : TypedFormula cData32703 :=
  (.conj cData34683 cData34691)

def cData34693 : TypedTerm cData32704 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData34694 : TypedTerm cData32704 cData11 :=
  (.snd cData34693)

def cData34695 : TypedTerm cData32704 cData10 :=
  (.snd cData34694)

def cData34696 : TypedTerm cData32704 cData5 :=
  (.fst cData34695)

def cData34697 : TypedTerm cData32704 cData4 :=
  (.fst cData34696)

def cData34698 : TypedTerm cData32704 cData4 :=
  (.star cData34697)

def cData34699 : TypedTerm cData32704 cData4 :=
  (.mul cData34698 cData32711)

def cData34700 : TypedTerm cData32704 cData4 :=
  (.snd cData34696)

def cData34701 : TypedTerm cData32704 cData4 :=
  (.star cData34700)

def cData34702 : TypedTerm cData32704 cData4 :=
  (.mul cData34701 cData32714)

def cData34703 : TypedTerm cData32704 cData4 :=
  (.add cData34699 cData34702)

def cData34704 : TypedTerm cData32704 cData4 :=
  .zero

def cData34705 : TypedFormula cData32704 :=
  (.eq cData34703 cData34704)

def cData34706 : TypedTerm cData32704 cData4 :=
  (.mul cData34697 cData32714)

def cData34707 : TypedTerm cData32704 cData4 :=
  (.mul cData34700 cData32711)

def cData34708 : TypedTerm cData32704 cData4 :=
  (.neg cData34707)

def cData34709 : TypedTerm cData32704 cData4 :=
  (.add cData34706 cData34708)

def cData34710 : TypedTerm cData32704 cData4 :=
  (.fst cData34694)

def cData34711 : TypedFormula cData32704 :=
  (.eq cData34709 cData34710)

def cData34712 : TypedFormula cData32704 :=
  (.conj cData34705 cData34711)

def cData34713 : TypedTerm cData32704 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData34714 : TypedTerm cData32704 cData7 :=
  (.fst cData34713)

def cData34715 : List Ty :=
  [cData5, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34716 : TypedTerm cData34715 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData34717 : TypedTerm cData34715 cData7 :=
  (.fst cData34716)

def cData34718 : TypedTerm cData34715 cData11 :=
  (.snd cData34716)

def cData34719 : TypedTerm cData34715 cData10 :=
  (.snd cData34718)

def cData34720 : TypedTerm cData34715 cData5 :=
  (.fst cData34719)

def cData34721 : TypedTerm cData34715 cData4 :=
  (.fst cData34720)

def cData34722 : TypedTerm cData34715 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData34723 : TypedTerm cData34715 cData4 :=
  (.fst cData34722)

def cData34724 : TypedTerm cData34715 cData4 :=
  (.star cData34723)

def cData34725 : TypedTerm cData34715 cData4 :=
  (.mul cData34721 cData34724)

def cData34726 : TypedTerm cData34715 cData4 :=
  (.star cData34721)

def cData34727 : TypedTerm cData34715 cData4 :=
  (.mul cData34723 cData34726)

def cData34728 : TypedTerm cData34715 cData4 :=
  (.neg cData34727)

def cData34729 : TypedTerm cData34715 cData4 :=
  (.add cData34725 cData34728)

def cData34730 : TypedTerm cData34715 cData4 :=
  (.snd cData34720)

def cData34731 : TypedTerm cData34715 cData4 :=
  (.snd cData34722)

def cData34732 : TypedTerm cData34715 cData4 :=
  (.star cData34731)

def cData34733 : TypedTerm cData34715 cData4 :=
  (.mul cData34730 cData34732)

def cData34734 : TypedTerm cData34715 cData4 :=
  (.star cData34730)

def cData34735 : TypedTerm cData34715 cData4 :=
  (.mul cData34731 cData34734)

def cData34736 : TypedTerm cData34715 cData4 :=
  (.neg cData34735)

def cData34737 : TypedTerm cData34715 cData4 :=
  (.add cData34733 cData34736)

def cData34738 : TypedTerm cData34715 cData4 :=
  (.add cData34729 cData34737)

def cData34739 : TypedTerm cData34715 cData4 :=
  (.add cData34729 cData34738)

def cData34740 : TypedTerm cData34715 cData5 :=
  (.bound (.succ .zero))

def cData34741 : TypedTerm cData34715 cData4 :=
  (.fst cData34740)

def cData34742 : TypedTerm cData34715 cData4 :=
  (.mul cData34739 cData34741)

def cData34743 : TypedTerm cData34715 cData4 :=
  (.mul cData34721 cData34732)

def cData34744 : TypedTerm cData34715 cData4 :=
  (.mul cData34723 cData34734)

def cData34745 : TypedTerm cData34715 cData4 :=
  (.neg cData34744)

def cData34746 : TypedTerm cData34715 cData4 :=
  (.add cData34743 cData34745)

def cData34747 : TypedTerm cData34715 cData4 :=
  (.snd cData34740)

def cData34748 : TypedTerm cData34715 cData4 :=
  (.mul cData34746 cData34747)

def cData34749 : TypedTerm cData34715 cData4 :=
  (.add cData34742 cData34748)

def cData34750 : TypedTerm cData34715 cData4 :=
  (.mul cData34730 cData34724)

def cData34751 : TypedTerm cData34715 cData4 :=
  (.mul cData34731 cData34726)

def cData34752 : TypedTerm cData34715 cData4 :=
  (.neg cData34751)

def cData34753 : TypedTerm cData34715 cData4 :=
  (.add cData34750 cData34752)

def cData34754 : TypedTerm cData34715 cData4 :=
  (.mul cData34753 cData34741)

def cData34755 : TypedTerm cData34715 cData4 :=
  (.add cData34737 cData34738)

def cData34756 : TypedTerm cData34715 cData4 :=
  (.mul cData34755 cData34747)

def cData34757 : TypedTerm cData34715 cData4 :=
  (.add cData34754 cData34756)

def cData34758 : TypedTerm cData34715 cData5 :=
  (.pair cData34749 cData34757)

def cData34759 : TypedTerm cData34715 cData6 :=
  (.app cData34717 cData34758)

def cData34760 : TypedTerm cData34715 cData5 :=
  (.bound .zero)

def cData34761 : TypedTerm cData34715 cData4 :=
  (.fst cData34760)

def cData34762 : TypedTerm cData34715 cData4 :=
  (.mul cData34739 cData34761)

def cData34763 : TypedTerm cData34715 cData4 :=
  (.snd cData34760)

def cData34764 : TypedTerm cData34715 cData4 :=
  (.mul cData34746 cData34763)

def cData34765 : TypedTerm cData34715 cData4 :=
  (.add cData34762 cData34764)

def cData34766 : TypedTerm cData34715 cData4 :=
  (.mul cData34753 cData34761)

def cData34767 : TypedTerm cData34715 cData4 :=
  (.mul cData34755 cData34763)

def cData34768 : TypedTerm cData34715 cData4 :=
  (.add cData34766 cData34767)

def cData34769 : TypedTerm cData34715 cData5 :=
  (.pair cData34765 cData34768)

def cData34770 : TypedTerm cData34715 cData4 :=
  (.app cData34759 cData34769)

def cData34771 : TypedTerm cData34338 cData6 :=
  (.lam cData34770)

def cData34772 : TypedTerm cData32704 cData7 :=
  (.lam cData34771)

def cData34773 : TypedFormula cData32704 :=
  (.eq cData34714 cData34772)

def cData34774 : TypedTerm cData32704 cData12 :=
  (.snd cData34713)

def cData34775 : TypedTerm cData32704 cData7 :=
  (.fst cData34774)

def cData34776 : TypedFormula cData32704 :=
  (.eq cData34775 cData34714)

def cData34777 : TypedTerm cData32704 cData11 :=
  (.snd cData34774)

def cData34778 : TypedTerm cData32704 cData4 :=
  (.fst cData34777)

def cData34779 : TypedFormula cData32704 :=
  (.eq cData34778 cData34710)

def cData34780 : TypedTerm cData32704 cData10 :=
  (.snd cData34777)

def cData34781 : TypedTerm cData32704 cData5 :=
  (.fst cData34780)

def cData34782 : TypedTerm cData32704 cData4 :=
  (.mul cData34697 cData32752)

def cData34783 : TypedTerm cData32704 cData4 :=
  (.mul cData32711 cData34698)

def cData34784 : TypedTerm cData32704 cData4 :=
  (.neg cData34783)

def cData34785 : TypedTerm cData32704 cData4 :=
  (.add cData34782 cData34784)

def cData34786 : TypedTerm cData32704 cData4 :=
  (.mul cData34700 cData32755)

def cData34787 : TypedTerm cData32704 cData4 :=
  (.mul cData32714 cData34701)

def cData34788 : TypedTerm cData32704 cData4 :=
  (.neg cData34787)

def cData34789 : TypedTerm cData32704 cData4 :=
  (.add cData34786 cData34788)

def cData34790 : TypedTerm cData32704 cData4 :=
  (.add cData34785 cData34789)

def cData34791 : TypedTerm cData32704 cData4 :=
  (.add cData34785 cData34790)

def cData34792 : TypedTerm cData32704 cData4 :=
  (.mul cData34791 cData34697)

def cData34793 : TypedTerm cData32704 cData4 :=
  (.mul cData34697 cData32755)

def cData34794 : TypedTerm cData32704 cData4 :=
  (.mul cData32711 cData34701)

def cData34795 : TypedTerm cData32704 cData4 :=
  (.neg cData34794)

def cData34796 : TypedTerm cData32704 cData4 :=
  (.add cData34793 cData34795)

def cData34797 : TypedTerm cData32704 cData4 :=
  (.mul cData34796 cData34700)

def cData34798 : TypedTerm cData32704 cData4 :=
  (.add cData34792 cData34797)

def cData34799 : TypedTerm cData32704 cData4 :=
  (.mul cData34700 cData32752)

def cData34800 : TypedTerm cData32704 cData4 :=
  (.mul cData32714 cData34698)

def cData34801 : TypedTerm cData32704 cData4 :=
  (.neg cData34800)

def cData34802 : TypedTerm cData32704 cData4 :=
  (.add cData34799 cData34801)

def cData34803 : TypedTerm cData32704 cData4 :=
  (.mul cData34802 cData34697)

def cData34804 : TypedTerm cData32704 cData4 :=
  (.add cData34789 cData34790)

def cData34805 : TypedTerm cData32704 cData4 :=
  (.mul cData34804 cData34700)

def cData34806 : TypedTerm cData32704 cData4 :=
  (.add cData34803 cData34805)

def cData34807 : TypedTerm cData32704 cData5 :=
  (.pair cData34798 cData34806)

def cData34808 : TypedFormula cData32704 :=
  (.eq cData34781 cData34807)

def cData34809 : List Ty :=
  [cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34810 : List Ty :=
  [cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34811 : TypedTerm cData34810 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData34812 : TypedTerm cData34810 cData11 :=
  (.snd cData34811)

def cData34813 : TypedTerm cData34810 cData10 :=
  (.snd cData34812)

def cData34814 : TypedTerm cData34810 cData9 :=
  (.snd cData34813)

def cData34815 : TypedTerm cData34810 cData8 :=
  (.bound (.succ .zero))

def cData34816 : TypedTerm cData34810 cData6 :=
  (.app cData34814 cData34815)

def cData34817 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34818 : TypedTerm cData34817 cData16 :=
  (.bound (.succ .zero))

def cData34819 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34820 : TypedTerm cData34819 cData15 :=
  (.bound .zero)

def cData34821 : TypedTerm cData34819 cData4 :=
  (.fst cData34820)

def cData34822 : TypedTerm cData34819 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))))

def cData34823 : TypedTerm cData34819 cData4 :=
  .one

def cData34824 : TypedTerm cData34819 cData5 :=
  (.bound (.succ .zero))

def cData34825 : TypedTerm cData34819 cData4 :=
  (.fst cData34824)

def cData34826 : TypedTerm cData34819 cData5 :=
  (.snd cData34820)

def cData34827 : TypedTerm cData34819 cData4 :=
  (.fst cData34826)

def cData34828 : TypedTerm cData34819 cData4 :=
  (.star cData34827)

def cData34829 : TypedTerm cData34819 cData4 :=
  (.mul cData34825 cData34828)

def cData34830 : TypedTerm cData34819 cData4 :=
  (.snd cData34824)

def cData34831 : TypedTerm cData34819 cData4 :=
  (.snd cData34826)

def cData34832 : TypedTerm cData34819 cData4 :=
  (.star cData34831)

def cData34833 : TypedTerm cData34819 cData4 :=
  (.mul cData34830 cData34832)

def cData34834 : TypedTerm cData34819 cData4 :=
  (.add cData34829 cData34833)

def cData34835 : TypedTerm cData34819 cData4 :=
  (.add cData34823 cData34834)

def cData34836 : TypedTerm cData34819 cData4 :=
  (.mul cData34835 cData34835)

def cData34837 : TypedTerm cData34819 cData4 :=
  (.mul cData34836 cData34835)

def cData34838 : TypedTerm cData34819 cData4 :=
  (.neg cData34834)

def cData34839 : TypedTerm cData34819 cData4 :=
  (.add cData34823 cData34838)

def cData34840 : TypedTerm cData34819 cData4 :=
  (.mul cData34839 cData34839)

def cData34841 : TypedTerm cData34819 cData4 :=
  (.mul cData34840 cData34839)

def cData34842 : TypedTerm cData34819 cData4 :=
  (.inv cData34841)

def cData34843 : TypedTerm cData34819 cData4 :=
  (.ite cData34822 cData34837 cData34842)

def cData34844 : TypedTerm cData34819 cData4 :=
  (.mul cData34821 cData34843)

def cData34845 : TypedTerm cData34817 cData4 :=
  (.sum cData34818 cData34844)

def cData34846 : TypedTerm cData34810 cData6 :=
  (.lam cData34845)

def cData34847 : TypedFormula cData34810 :=
  (.eq cData34816 cData34846)

def cData34848 : TypedTerm cData34810 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData34849 : TypedTerm cData34810 cData12 :=
  (.snd cData34848)

def cData34850 : TypedTerm cData34810 cData11 :=
  (.snd cData34849)

def cData34851 : TypedTerm cData34810 cData10 :=
  (.snd cData34850)

def cData34852 : TypedTerm cData34810 cData9 :=
  (.snd cData34851)

def cData34853 : TypedTerm cData34810 cData6 :=
  (.app cData34852 cData34815)

def cData34854 : TypedTerm cData34819 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))

def cData34855 : TypedTerm cData34819 cData11 :=
  (.snd cData34854)

def cData34856 : TypedTerm cData34819 cData10 :=
  (.snd cData34855)

def cData34857 : TypedTerm cData34819 cData5 :=
  (.fst cData34856)

def cData34858 : TypedTerm cData34819 cData4 :=
  (.fst cData34857)

def cData34859 : TypedTerm cData34819 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData34860 : TypedTerm cData34819 cData4 :=
  (.fst cData34859)

def cData34861 : TypedTerm cData34819 cData4 :=
  (.star cData34860)

def cData34862 : TypedTerm cData34819 cData4 :=
  (.mul cData34858 cData34861)

def cData34863 : TypedTerm cData34819 cData4 :=
  (.star cData34858)

def cData34864 : TypedTerm cData34819 cData4 :=
  (.mul cData34860 cData34863)

def cData34865 : TypedTerm cData34819 cData4 :=
  (.neg cData34864)

def cData34866 : TypedTerm cData34819 cData4 :=
  (.add cData34862 cData34865)

def cData34867 : TypedTerm cData34819 cData4 :=
  (.snd cData34857)

def cData34868 : TypedTerm cData34819 cData4 :=
  (.snd cData34859)

def cData34869 : TypedTerm cData34819 cData4 :=
  (.star cData34868)

def cData34870 : TypedTerm cData34819 cData4 :=
  (.mul cData34867 cData34869)

def cData34871 : TypedTerm cData34819 cData4 :=
  (.star cData34867)

def cData34872 : TypedTerm cData34819 cData4 :=
  (.mul cData34868 cData34871)

def cData34873 : TypedTerm cData34819 cData4 :=
  (.neg cData34872)

def cData34874 : TypedTerm cData34819 cData4 :=
  (.add cData34870 cData34873)

def cData34875 : TypedTerm cData34819 cData4 :=
  (.add cData34866 cData34874)

def cData34876 : TypedTerm cData34819 cData4 :=
  (.add cData34866 cData34875)

def cData34877 : TypedTerm cData34819 cData4 :=
  (.mul cData34876 cData34827)

def cData34878 : TypedTerm cData34819 cData4 :=
  (.mul cData34858 cData34869)

def cData34879 : TypedTerm cData34819 cData4 :=
  (.mul cData34860 cData34871)

def cData34880 : TypedTerm cData34819 cData4 :=
  (.neg cData34879)

def cData34881 : TypedTerm cData34819 cData4 :=
  (.add cData34878 cData34880)

def cData34882 : TypedTerm cData34819 cData4 :=
  (.mul cData34881 cData34831)

def cData34883 : TypedTerm cData34819 cData4 :=
  (.add cData34877 cData34882)

def cData34884 : TypedTerm cData34819 cData4 :=
  (.mul cData34867 cData34861)

def cData34885 : TypedTerm cData34819 cData4 :=
  (.mul cData34868 cData34863)

def cData34886 : TypedTerm cData34819 cData4 :=
  (.neg cData34885)

def cData34887 : TypedTerm cData34819 cData4 :=
  (.add cData34884 cData34886)

def cData34888 : TypedTerm cData34819 cData4 :=
  (.mul cData34887 cData34827)

def cData34889 : TypedTerm cData34819 cData4 :=
  (.add cData34874 cData34875)

def cData34890 : TypedTerm cData34819 cData4 :=
  (.mul cData34889 cData34831)

def cData34891 : TypedTerm cData34819 cData4 :=
  (.add cData34888 cData34890)

def cData34892 : TypedTerm cData34819 cData5 :=
  (.pair cData34883 cData34891)

def cData34893 : TypedTerm cData34819 cData4 :=
  (.fst cData34892)

def cData34894 : TypedTerm cData34819 cData4 :=
  (.star cData34893)

def cData34895 : TypedTerm cData34819 cData4 :=
  (.mul cData34825 cData34894)

def cData34896 : TypedTerm cData34819 cData4 :=
  (.snd cData34892)

def cData34897 : TypedTerm cData34819 cData4 :=
  (.star cData34896)

def cData34898 : TypedTerm cData34819 cData4 :=
  (.mul cData34830 cData34897)

def cData34899 : TypedTerm cData34819 cData4 :=
  (.add cData34895 cData34898)

def cData34900 : TypedTerm cData34819 cData4 :=
  (.add cData34823 cData34899)

def cData34901 : TypedTerm cData34819 cData4 :=
  (.mul cData34900 cData34900)

def cData34902 : TypedTerm cData34819 cData4 :=
  (.mul cData34901 cData34900)

def cData34903 : TypedTerm cData34819 cData4 :=
  (.neg cData34899)

def cData34904 : TypedTerm cData34819 cData4 :=
  (.add cData34823 cData34903)

def cData34905 : TypedTerm cData34819 cData4 :=
  (.mul cData34904 cData34904)

def cData34906 : TypedTerm cData34819 cData4 :=
  (.mul cData34905 cData34904)

def cData34907 : TypedTerm cData34819 cData4 :=
  (.inv cData34906)

def cData34908 : TypedTerm cData34819 cData4 :=
  (.ite cData34822 cData34902 cData34907)

def cData34909 : TypedTerm cData34819 cData4 :=
  (.mul cData34821 cData34908)

def cData34910 : TypedTerm cData34817 cData4 :=
  (.sum cData34818 cData34909)

def cData34911 : TypedTerm cData34810 cData6 :=
  (.lam cData34910)

def cData34912 : TypedFormula cData34810 :=
  (.eq cData34853 cData34911)

def cData34913 : TypedFormula cData34810 :=
  (.imp cData34847 cData34912)

def cData34914 : TypedFormula cData34809 :=
  (.all cData16 cData34913)

def cData34915 : TypedFormula cData32704 :=
  (.all cData8 cData34914)

def cData34916 : TypedFormula cData32704 :=
  (.conj cData34808 cData34915)

def cData34917 : TypedFormula cData32704 :=
  (.conj cData34779 cData34916)

def cData34918 : TypedFormula cData32704 :=
  (.conj cData34776 cData34917)

def cData34919 : TypedFormula cData32704 :=
  (.conj cData34773 cData34918)

def cData34920 : TypedFormula cData32704 :=
  (.conj cData34712 cData34919)

def cData34921 : TypedFormula cData32703 :=
  (.ex cData5 cData34920)

def cData34922 : TypedFormula cData32703 :=
  (.conj cData34692 cData34921)

def cData34923 : TypedFormula cData32703 :=
  (.conj cData34677 cData34922)

def cData34924 : TypedTerm cData32703 cData4 :=
  (.fst cData34562)

def cData34925 : TypedTerm cData32703 cData4 :=
  (.mul cData34318 cData34924)

def cData34926 : TypedTerm cData32703 cData4 :=
  (.snd cData34562)

def cData34927 : TypedTerm cData32703 cData4 :=
  (.mul cData34323 cData34926)

def cData34928 : TypedTerm cData32703 cData4 :=
  (.add cData34925 cData34927)

def cData34929 : TypedFormula cData32703 :=
  (.eq cData34928 cData34327)

def cData34930 : TypedTerm cData32703 cData4 :=
  (.mul cData34317 cData34926)

def cData34931 : TypedTerm cData32703 cData4 :=
  (.mul cData34322 cData34924)

def cData34932 : TypedTerm cData32703 cData4 :=
  (.neg cData34931)

def cData34933 : TypedTerm cData32703 cData4 :=
  (.add cData34930 cData34932)

def cData34934 : TypedFormula cData32703 :=
  (.eq cData34933 cData34333)

def cData34935 : TypedFormula cData32703 :=
  (.conj cData34929 cData34934)

def cData34936 : TypedTerm cData32704 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData34937 : TypedFormula cData32704 :=
  (.eq cData32710 cData34936)

def cData34938 : TypedFormula cData32704 :=
  (.imp cData34712 cData34937)

def cData34939 : TypedFormula cData32703 :=
  (.all cData5 cData34938)

def cData34940 : TypedFormula cData32703 :=
  (.conj cData34935 cData34939)

def cData34941 : TypedFormula cData34434 :=
  (.ex cData16 cData34472)

def cData34942 : TypedFormula cData32703 :=
  (.all cData8 cData34941)

def cData34943 : TypedFormula cData32703 :=
  (.conj cData34942 cData34692)

def cData34944 : List (TypedFormula cData32703) :=
  [cData34612, cData34631, cData34661, cData34674, cData34923, cData34940, cData34943]

def cData34945 : TypedTerm cData32704 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData34946 : TypedTerm cData32704 cData11 :=
  (.snd cData34945)

def cData34947 : TypedTerm cData32704 cData10 :=
  (.snd cData34946)

def cData34948 : TypedTerm cData32704 cData9 :=
  (.snd cData34947)

def cData34949 : TypedTerm cData32704 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData34950 : TypedTerm cData32704 cData6 :=
  (.app cData34948 cData34949)

def cData34951 : TypedTerm cData34338 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData34952 : List Ty :=
  [cData15, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData34953 : TypedTerm cData34952 cData15 :=
  (.bound .zero)

def cData34954 : TypedTerm cData34952 cData4 :=
  (.fst cData34953)

def cData34955 : TypedTerm cData34952 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData34956 : TypedTerm cData34952 cData4 :=
  .one

def cData34957 : TypedTerm cData34952 cData5 :=
  (.bound (.succ .zero))

def cData34958 : TypedTerm cData34952 cData4 :=
  (.fst cData34957)

def cData34959 : TypedTerm cData34952 cData5 :=
  (.snd cData34953)

def cData34960 : TypedTerm cData34952 cData4 :=
  (.fst cData34959)

def cData34961 : TypedTerm cData34952 cData4 :=
  (.star cData34960)

def cData34962 : TypedTerm cData34952 cData4 :=
  (.mul cData34958 cData34961)

def cData34963 : TypedTerm cData34952 cData4 :=
  (.snd cData34957)

def cData34964 : TypedTerm cData34952 cData4 :=
  (.snd cData34959)

def cData34965 : TypedTerm cData34952 cData4 :=
  (.star cData34964)

def cData34966 : TypedTerm cData34952 cData4 :=
  (.mul cData34963 cData34965)

def cData34967 : TypedTerm cData34952 cData4 :=
  (.add cData34962 cData34966)

def cData34968 : TypedTerm cData34952 cData4 :=
  (.add cData34956 cData34967)

def cData34969 : TypedTerm cData34952 cData4 :=
  (.mul cData34968 cData34968)

def cData34970 : TypedTerm cData34952 cData4 :=
  (.mul cData34969 cData34968)

def cData34971 : TypedTerm cData34952 cData4 :=
  (.neg cData34967)

def cData34972 : TypedTerm cData34952 cData4 :=
  (.add cData34956 cData34971)

def cData34973 : TypedTerm cData34952 cData4 :=
  (.mul cData34972 cData34972)

def cData34974 : TypedTerm cData34952 cData4 :=
  (.mul cData34973 cData34972)

def cData34975 : TypedTerm cData34952 cData4 :=
  (.inv cData34974)

def cData34976 : TypedTerm cData34952 cData4 :=
  (.ite cData34955 cData34970 cData34975)

def cData34977 : TypedTerm cData34952 cData4 :=
  (.mul cData34954 cData34976)

def cData34978 : TypedTerm cData34338 cData4 :=
  (.sum cData34951 cData34977)

def cData34979 : TypedTerm cData32704 cData6 :=
  (.lam cData34978)

def cData34980 : TypedFormula cData32704 :=
  (.eq cData34950 cData34979)

def cData34981 : TypedTerm cData32704 cData5 :=
  (.fst cData34947)

def cData34982 : TypedTerm cData32704 cData4 :=
  (.fst cData34981)

def cData34983 : TypedTerm cData32704 cData4 :=
  (.star cData34982)

def cData34984 : TypedTerm cData32704 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData34985 : TypedTerm cData32704 cData4 :=
  (.fst cData34984)

def cData34986 : TypedTerm cData32704 cData4 :=
  (.mul cData34983 cData34985)

def cData34987 : TypedTerm cData32704 cData4 :=
  (.snd cData34981)

def cData34988 : TypedTerm cData32704 cData4 :=
  (.star cData34987)

def cData34989 : TypedTerm cData32704 cData4 :=
  (.snd cData34984)

def cData34990 : TypedTerm cData32704 cData4 :=
  (.mul cData34988 cData34989)

def cData34991 : TypedTerm cData32704 cData4 :=
  (.add cData34986 cData34990)

def cData34992 : TypedFormula cData32704 :=
  (.eq cData34991 cData34704)

def cData34993 : TypedTerm cData32704 cData4 :=
  (.mul cData34982 cData34989)

def cData34994 : TypedTerm cData32704 cData4 :=
  (.mul cData34987 cData34985)

def cData34995 : TypedTerm cData32704 cData4 :=
  (.neg cData34994)

def cData34996 : TypedTerm cData32704 cData4 :=
  (.add cData34993 cData34995)

def cData34997 : TypedTerm cData32704 cData4 :=
  (.fst cData34946)

def cData34998 : TypedFormula cData32704 :=
  (.eq cData34996 cData34997)

def cData34999 : TypedFormula cData32704 :=
  (.conj cData34992 cData34998)

def cData35000 : TypedTerm cData32704 cData7 :=
  (.fst cData34945)

def cData35001 : TypedTerm cData34715 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData35002 : TypedTerm cData34715 cData4 :=
  .one

def cData35003 : TypedTerm cData34715 cData4 :=
  (.star cData34761)

def cData35004 : TypedTerm cData34715 cData4 :=
  (.mul cData34741 cData35003)

def cData35005 : TypedTerm cData34715 cData4 :=
  (.star cData34763)

def cData35006 : TypedTerm cData34715 cData4 :=
  (.mul cData34747 cData35005)

def cData35007 : TypedTerm cData34715 cData4 :=
  (.add cData35004 cData35006)

def cData35008 : TypedTerm cData34715 cData4 :=
  (.add cData35002 cData35007)

def cData35009 : TypedTerm cData34715 cData4 :=
  (.mul cData35008 cData35008)

def cData35010 : TypedTerm cData34715 cData4 :=
  (.mul cData35009 cData35008)

def cData35011 : TypedTerm cData34715 cData4 :=
  (.neg cData35007)

def cData35012 : TypedTerm cData34715 cData4 :=
  (.add cData35002 cData35011)

def cData35013 : TypedTerm cData34715 cData4 :=
  (.mul cData35012 cData35012)

def cData35014 : TypedTerm cData34715 cData4 :=
  (.mul cData35013 cData35012)

def cData35015 : TypedTerm cData34715 cData4 :=
  (.inv cData35014)

def cData35016 : TypedTerm cData34715 cData4 :=
  (.ite cData35001 cData35010 cData35015)

def cData35017 : TypedTerm cData34338 cData6 :=
  (.lam cData35016)

def cData35018 : TypedTerm cData32704 cData7 :=
  (.lam cData35017)

def cData35019 : TypedFormula cData32704 :=
  (.eq cData35000 cData35018)

def cData35020 : TypedTerm cData32704 cData4 :=
  (.star cData34997)

def cData35021 : TypedTerm cData32704 cData4 :=
  (.mul cData35020 cData34997)

def cData35022 : TypedFormula cData32704 :=
  (.eq cData35021 cData32706)

def cData35023 : TypedTerm cData32704 cData4 :=
  (.mul cData34983 cData34982)

def cData35024 : TypedTerm cData32704 cData4 :=
  (.mul cData34988 cData34987)

def cData35025 : TypedTerm cData32704 cData4 :=
  (.add cData35023 cData35024)

def cData35026 : TypedFormula cData32704 :=
  (.eq cData35025 cData32706)

def cData35027 : TypedFormula cData32704 :=
  (.conj cData35022 cData35026)

def cData35028 : TypedFormula cData32704 :=
  (.conj cData35019 cData35027)

def cData35029 : TypedTerm cData34810 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData35030 : TypedTerm cData34810 cData11 :=
  (.snd cData35029)

def cData35031 : TypedTerm cData34810 cData10 :=
  (.snd cData35030)

def cData35032 : TypedTerm cData34810 cData9 :=
  (.snd cData35031)

def cData35033 : TypedTerm cData34810 cData6 :=
  (.app cData35032 cData34815)

def cData35034 : TypedTerm cData34819 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData35035 : TypedTerm cData34819 cData4 :=
  (.ite cData35034 cData34837 cData34842)

def cData35036 : TypedTerm cData34819 cData4 :=
  (.mul cData34821 cData35035)

def cData35037 : TypedTerm cData34817 cData4 :=
  (.sum cData34818 cData35036)

def cData35038 : TypedTerm cData34810 cData6 :=
  (.lam cData35037)

def cData35039 : TypedFormula cData34810 :=
  (.eq cData35033 cData35038)

def cData35040 : TypedFormula cData34809 :=
  (.ex cData16 cData35039)

def cData35041 : TypedFormula cData32704 :=
  (.all cData8 cData35040)

def cData35042 : TypedFormula cData34810 :=
  (.eq cData34853 cData34846)

def cData35043 : TypedFormula cData34809 :=
  (.ex cData16 cData35042)

def cData35044 : TypedFormula cData32704 :=
  (.all cData8 cData35043)

def cData35045 : TypedTerm cData32704 cData7 :=
  (.fst cData34693)

def cData35046 : TypedTerm cData34715 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData35047 : TypedTerm cData34715 cData4 :=
  (.ite cData35046 cData35010 cData35015)

def cData35048 : TypedTerm cData34338 cData6 :=
  (.lam cData35047)

def cData35049 : TypedTerm cData32704 cData7 :=
  (.lam cData35048)

def cData35050 : TypedFormula cData32704 :=
  (.eq cData35045 cData35049)

def cData35051 : TypedTerm cData32704 cData4 :=
  (.star cData34710)

def cData35052 : TypedTerm cData32704 cData4 :=
  (.mul cData35051 cData34710)

def cData35053 : TypedFormula cData32704 :=
  (.eq cData35052 cData32706)

def cData35054 : TypedTerm cData32704 cData4 :=
  (.mul cData34698 cData34697)

def cData35055 : TypedTerm cData32704 cData4 :=
  (.mul cData34701 cData34700)

def cData35056 : TypedTerm cData32704 cData4 :=
  (.add cData35054 cData35055)

def cData35057 : TypedFormula cData32704 :=
  (.eq cData35056 cData32706)

def cData35058 : TypedFormula cData32704 :=
  (.conj cData35053 cData35057)

def cData35059 : TypedFormula cData32704 :=
  (.conj cData35050 cData35058)

def cData35060 : TypedTerm cData34338 cData4 :=
  (.mul cData34349 cData34384)

def cData35061 : TypedTerm cData34338 cData4 :=
  (.mul cData34357 cData34386)

def cData35062 : TypedTerm cData34338 cData4 :=
  (.add cData35060 cData35061)

def cData35063 : TypedTerm cData34338 cData4 :=
  .zero

def cData35064 : TypedFormula cData34338 :=
  (.eq cData35062 cData35063)

def cData35065 : TypedTerm cData34338 cData4 :=
  (.mul cData34344 cData34386)

def cData35066 : TypedTerm cData34338 cData4 :=
  (.mul cData34353 cData34384)

def cData35067 : TypedTerm cData34338 cData4 :=
  (.neg cData35066)

def cData35068 : TypedTerm cData34338 cData4 :=
  (.add cData35065 cData35067)

def cData35069 : TypedTerm cData34338 cData4 :=
  (.fst cData34341)

def cData35070 : TypedFormula cData34338 :=
  (.eq cData35068 cData35069)

def cData35071 : TypedFormula cData34338 :=
  (.conj cData35064 cData35070)

def cData35072 : TypedTerm cData34338 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData35073 : TypedTerm cData34338 cData7 :=
  (.fst cData35072)

def cData35074 : List Ty :=
  [cData5, cData5, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35075 : TypedTerm cData35074 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData35076 : TypedTerm cData35074 cData7 :=
  (.fst cData35075)

def cData35077 : TypedTerm cData35074 cData11 :=
  (.snd cData35075)

def cData35078 : TypedTerm cData35074 cData10 :=
  (.snd cData35077)

def cData35079 : TypedTerm cData35074 cData5 :=
  (.fst cData35078)

def cData35080 : TypedTerm cData35074 cData4 :=
  (.fst cData35079)

def cData35081 : TypedTerm cData35074 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData35082 : TypedTerm cData35074 cData4 :=
  (.fst cData35081)

def cData35083 : TypedTerm cData35074 cData4 :=
  (.star cData35082)

def cData35084 : TypedTerm cData35074 cData4 :=
  (.mul cData35080 cData35083)

def cData35085 : TypedTerm cData35074 cData4 :=
  (.star cData35080)

def cData35086 : TypedTerm cData35074 cData4 :=
  (.mul cData35082 cData35085)

def cData35087 : TypedTerm cData35074 cData4 :=
  (.neg cData35086)

def cData35088 : TypedTerm cData35074 cData4 :=
  (.add cData35084 cData35087)

def cData35089 : TypedTerm cData35074 cData4 :=
  (.snd cData35079)

def cData35090 : TypedTerm cData35074 cData4 :=
  (.snd cData35081)

def cData35091 : TypedTerm cData35074 cData4 :=
  (.star cData35090)

def cData35092 : TypedTerm cData35074 cData4 :=
  (.mul cData35089 cData35091)

def cData35093 : TypedTerm cData35074 cData4 :=
  (.star cData35089)

def cData35094 : TypedTerm cData35074 cData4 :=
  (.mul cData35090 cData35093)

def cData35095 : TypedTerm cData35074 cData4 :=
  (.neg cData35094)

def cData35096 : TypedTerm cData35074 cData4 :=
  (.add cData35092 cData35095)

def cData35097 : TypedTerm cData35074 cData4 :=
  (.add cData35088 cData35096)

def cData35098 : TypedTerm cData35074 cData4 :=
  (.add cData35088 cData35097)

def cData35099 : TypedTerm cData35074 cData5 :=
  (.bound (.succ .zero))

def cData35100 : TypedTerm cData35074 cData4 :=
  (.fst cData35099)

def cData35101 : TypedTerm cData35074 cData4 :=
  (.mul cData35098 cData35100)

def cData35102 : TypedTerm cData35074 cData4 :=
  (.mul cData35080 cData35091)

def cData35103 : TypedTerm cData35074 cData4 :=
  (.mul cData35082 cData35093)

def cData35104 : TypedTerm cData35074 cData4 :=
  (.neg cData35103)

def cData35105 : TypedTerm cData35074 cData4 :=
  (.add cData35102 cData35104)

def cData35106 : TypedTerm cData35074 cData4 :=
  (.snd cData35099)

def cData35107 : TypedTerm cData35074 cData4 :=
  (.mul cData35105 cData35106)

def cData35108 : TypedTerm cData35074 cData4 :=
  (.add cData35101 cData35107)

def cData35109 : TypedTerm cData35074 cData4 :=
  (.mul cData35089 cData35083)

def cData35110 : TypedTerm cData35074 cData4 :=
  (.mul cData35090 cData35085)

def cData35111 : TypedTerm cData35074 cData4 :=
  (.neg cData35110)

def cData35112 : TypedTerm cData35074 cData4 :=
  (.add cData35109 cData35111)

def cData35113 : TypedTerm cData35074 cData4 :=
  (.mul cData35112 cData35100)

def cData35114 : TypedTerm cData35074 cData4 :=
  (.add cData35096 cData35097)

def cData35115 : TypedTerm cData35074 cData4 :=
  (.mul cData35114 cData35106)

def cData35116 : TypedTerm cData35074 cData4 :=
  (.add cData35113 cData35115)

def cData35117 : TypedTerm cData35074 cData5 :=
  (.pair cData35108 cData35116)

def cData35118 : TypedTerm cData35074 cData6 :=
  (.app cData35076 cData35117)

def cData35119 : TypedTerm cData35074 cData5 :=
  (.bound .zero)

def cData35120 : TypedTerm cData35074 cData4 :=
  (.fst cData35119)

def cData35121 : TypedTerm cData35074 cData4 :=
  (.mul cData35098 cData35120)

def cData35122 : TypedTerm cData35074 cData4 :=
  (.snd cData35119)

def cData35123 : TypedTerm cData35074 cData4 :=
  (.mul cData35105 cData35122)

def cData35124 : TypedTerm cData35074 cData4 :=
  (.add cData35121 cData35123)

def cData35125 : TypedTerm cData35074 cData4 :=
  (.mul cData35112 cData35120)

def cData35126 : TypedTerm cData35074 cData4 :=
  (.mul cData35114 cData35122)

def cData35127 : TypedTerm cData35074 cData4 :=
  (.add cData35125 cData35126)

def cData35128 : TypedTerm cData35074 cData5 :=
  (.pair cData35124 cData35127)

def cData35129 : TypedTerm cData35074 cData4 :=
  (.app cData35118 cData35128)

def cData35130 : TypedTerm cData34715 cData6 :=
  (.lam cData35129)

def cData35131 : TypedTerm cData34338 cData7 :=
  (.lam cData35130)

def cData35132 : TypedFormula cData34338 :=
  (.eq cData35073 cData35131)

def cData35133 : TypedTerm cData34338 cData12 :=
  (.snd cData35072)

def cData35134 : TypedTerm cData34338 cData7 :=
  (.fst cData35133)

def cData35135 : TypedFormula cData34338 :=
  (.eq cData35134 cData35073)

def cData35136 : TypedTerm cData34338 cData11 :=
  (.snd cData35133)

def cData35137 : TypedTerm cData34338 cData4 :=
  (.fst cData35136)

def cData35138 : TypedFormula cData34338 :=
  (.eq cData35137 cData35069)

def cData35139 : TypedTerm cData34338 cData10 :=
  (.snd cData35136)

def cData35140 : TypedTerm cData34338 cData5 :=
  (.fst cData35139)

def cData35141 : TypedTerm cData34338 cData4 :=
  (.mul cData34344 cData34635)

def cData35142 : TypedTerm cData34338 cData4 :=
  (.mul cData34384 cData34349)

def cData35143 : TypedTerm cData34338 cData4 :=
  (.neg cData35142)

def cData35144 : TypedTerm cData34338 cData4 :=
  (.add cData35141 cData35143)

def cData35145 : TypedTerm cData34338 cData4 :=
  (.mul cData34353 cData34637)

def cData35146 : TypedTerm cData34338 cData4 :=
  (.mul cData34386 cData34357)

def cData35147 : TypedTerm cData34338 cData4 :=
  (.neg cData35146)

def cData35148 : TypedTerm cData34338 cData4 :=
  (.add cData35145 cData35147)

def cData35149 : TypedTerm cData34338 cData4 :=
  (.add cData35144 cData35148)

def cData35150 : TypedTerm cData34338 cData4 :=
  (.add cData35144 cData35149)

def cData35151 : TypedTerm cData34338 cData4 :=
  (.mul cData35150 cData34344)

def cData35152 : TypedTerm cData34338 cData4 :=
  (.mul cData34344 cData34637)

def cData35153 : TypedTerm cData34338 cData4 :=
  (.mul cData34384 cData34357)

def cData35154 : TypedTerm cData34338 cData4 :=
  (.neg cData35153)

def cData35155 : TypedTerm cData34338 cData4 :=
  (.add cData35152 cData35154)

def cData35156 : TypedTerm cData34338 cData4 :=
  (.mul cData35155 cData34353)

def cData35157 : TypedTerm cData34338 cData4 :=
  (.add cData35151 cData35156)

def cData35158 : TypedTerm cData34338 cData4 :=
  (.mul cData34353 cData34635)

def cData35159 : TypedTerm cData34338 cData4 :=
  (.mul cData34386 cData34349)

def cData35160 : TypedTerm cData34338 cData4 :=
  (.neg cData35159)

def cData35161 : TypedTerm cData34338 cData4 :=
  (.add cData35158 cData35160)

def cData35162 : TypedTerm cData34338 cData4 :=
  (.mul cData35161 cData34344)

def cData35163 : TypedTerm cData34338 cData4 :=
  (.add cData35148 cData35149)

def cData35164 : TypedTerm cData34338 cData4 :=
  (.mul cData35163 cData34353)

def cData35165 : TypedTerm cData34338 cData4 :=
  (.add cData35162 cData35164)

def cData35166 : TypedTerm cData34338 cData5 :=
  (.pair cData35157 cData35165)

def cData35167 : TypedFormula cData34338 :=
  (.eq cData35140 cData35166)

def cData35168 : List Ty :=
  [cData8, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35169 : List Ty :=
  [cData16, cData8, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35170 : TypedTerm cData35169 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData35171 : TypedTerm cData35169 cData11 :=
  (.snd cData35170)

def cData35172 : TypedTerm cData35169 cData10 :=
  (.snd cData35171)

def cData35173 : TypedTerm cData35169 cData9 :=
  (.snd cData35172)

def cData35174 : TypedTerm cData35169 cData8 :=
  (.bound (.succ .zero))

def cData35175 : TypedTerm cData35169 cData6 :=
  (.app cData35173 cData35174)

def cData35176 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35177 : TypedTerm cData35176 cData16 :=
  (.bound (.succ .zero))

def cData35178 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35179 : TypedTerm cData35178 cData15 :=
  (.bound .zero)

def cData35180 : TypedTerm cData35178 cData4 :=
  (.fst cData35179)

def cData35181 : TypedTerm cData35178 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))))

def cData35182 : TypedTerm cData35178 cData4 :=
  .one

def cData35183 : TypedTerm cData35178 cData5 :=
  (.bound (.succ .zero))

def cData35184 : TypedTerm cData35178 cData4 :=
  (.fst cData35183)

def cData35185 : TypedTerm cData35178 cData5 :=
  (.snd cData35179)

def cData35186 : TypedTerm cData35178 cData4 :=
  (.fst cData35185)

def cData35187 : TypedTerm cData35178 cData4 :=
  (.star cData35186)

def cData35188 : TypedTerm cData35178 cData4 :=
  (.mul cData35184 cData35187)

def cData35189 : TypedTerm cData35178 cData4 :=
  (.snd cData35183)

def cData35190 : TypedTerm cData35178 cData4 :=
  (.snd cData35185)

def cData35191 : TypedTerm cData35178 cData4 :=
  (.star cData35190)

def cData35192 : TypedTerm cData35178 cData4 :=
  (.mul cData35189 cData35191)

def cData35193 : TypedTerm cData35178 cData4 :=
  (.add cData35188 cData35192)

def cData35194 : TypedTerm cData35178 cData4 :=
  (.add cData35182 cData35193)

def cData35195 : TypedTerm cData35178 cData4 :=
  (.mul cData35194 cData35194)

def cData35196 : TypedTerm cData35178 cData4 :=
  (.mul cData35195 cData35194)

def cData35197 : TypedTerm cData35178 cData4 :=
  (.neg cData35193)

def cData35198 : TypedTerm cData35178 cData4 :=
  (.add cData35182 cData35197)

def cData35199 : TypedTerm cData35178 cData4 :=
  (.mul cData35198 cData35198)

def cData35200 : TypedTerm cData35178 cData4 :=
  (.mul cData35199 cData35198)

def cData35201 : TypedTerm cData35178 cData4 :=
  (.inv cData35200)

def cData35202 : TypedTerm cData35178 cData4 :=
  (.ite cData35181 cData35196 cData35201)

def cData35203 : TypedTerm cData35178 cData4 :=
  (.mul cData35180 cData35202)

def cData35204 : TypedTerm cData35176 cData4 :=
  (.sum cData35177 cData35203)

def cData35205 : TypedTerm cData35169 cData6 :=
  (.lam cData35204)

def cData35206 : TypedFormula cData35169 :=
  (.eq cData35175 cData35205)

def cData35207 : TypedTerm cData35169 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData35208 : TypedTerm cData35169 cData12 :=
  (.snd cData35207)

def cData35209 : TypedTerm cData35169 cData11 :=
  (.snd cData35208)

def cData35210 : TypedTerm cData35169 cData10 :=
  (.snd cData35209)

def cData35211 : TypedTerm cData35169 cData9 :=
  (.snd cData35210)

def cData35212 : TypedTerm cData35169 cData6 :=
  (.app cData35211 cData35174)

def cData35213 : TypedTerm cData35178 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))))

def cData35214 : TypedTerm cData35178 cData11 :=
  (.snd cData35213)

def cData35215 : TypedTerm cData35178 cData10 :=
  (.snd cData35214)

def cData35216 : TypedTerm cData35178 cData5 :=
  (.fst cData35215)

def cData35217 : TypedTerm cData35178 cData4 :=
  (.fst cData35216)

def cData35218 : TypedTerm cData35178 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData35219 : TypedTerm cData35178 cData4 :=
  (.fst cData35218)

def cData35220 : TypedTerm cData35178 cData4 :=
  (.star cData35219)

def cData35221 : TypedTerm cData35178 cData4 :=
  (.mul cData35217 cData35220)

def cData35222 : TypedTerm cData35178 cData4 :=
  (.star cData35217)

def cData35223 : TypedTerm cData35178 cData4 :=
  (.mul cData35219 cData35222)

def cData35224 : TypedTerm cData35178 cData4 :=
  (.neg cData35223)

def cData35225 : TypedTerm cData35178 cData4 :=
  (.add cData35221 cData35224)

def cData35226 : TypedTerm cData35178 cData4 :=
  (.snd cData35216)

def cData35227 : TypedTerm cData35178 cData4 :=
  (.snd cData35218)

def cData35228 : TypedTerm cData35178 cData4 :=
  (.star cData35227)

def cData35229 : TypedTerm cData35178 cData4 :=
  (.mul cData35226 cData35228)

def cData35230 : TypedTerm cData35178 cData4 :=
  (.star cData35226)

def cData35231 : TypedTerm cData35178 cData4 :=
  (.mul cData35227 cData35230)

def cData35232 : TypedTerm cData35178 cData4 :=
  (.neg cData35231)

def cData35233 : TypedTerm cData35178 cData4 :=
  (.add cData35229 cData35232)

def cData35234 : TypedTerm cData35178 cData4 :=
  (.add cData35225 cData35233)

def cData35235 : TypedTerm cData35178 cData4 :=
  (.add cData35225 cData35234)

def cData35236 : TypedTerm cData35178 cData4 :=
  (.mul cData35235 cData35186)

def cData35237 : TypedTerm cData35178 cData4 :=
  (.mul cData35217 cData35228)

def cData35238 : TypedTerm cData35178 cData4 :=
  (.mul cData35219 cData35230)

def cData35239 : TypedTerm cData35178 cData4 :=
  (.neg cData35238)

def cData35240 : TypedTerm cData35178 cData4 :=
  (.add cData35237 cData35239)

def cData35241 : TypedTerm cData35178 cData4 :=
  (.mul cData35240 cData35190)

def cData35242 : TypedTerm cData35178 cData4 :=
  (.add cData35236 cData35241)

def cData35243 : TypedTerm cData35178 cData4 :=
  (.mul cData35226 cData35220)

def cData35244 : TypedTerm cData35178 cData4 :=
  (.mul cData35227 cData35222)

def cData35245 : TypedTerm cData35178 cData4 :=
  (.neg cData35244)

def cData35246 : TypedTerm cData35178 cData4 :=
  (.add cData35243 cData35245)

def cData35247 : TypedTerm cData35178 cData4 :=
  (.mul cData35246 cData35186)

def cData35248 : TypedTerm cData35178 cData4 :=
  (.add cData35233 cData35234)

def cData35249 : TypedTerm cData35178 cData4 :=
  (.mul cData35248 cData35190)

def cData35250 : TypedTerm cData35178 cData4 :=
  (.add cData35247 cData35249)

def cData35251 : TypedTerm cData35178 cData5 :=
  (.pair cData35242 cData35250)

def cData35252 : TypedTerm cData35178 cData4 :=
  (.fst cData35251)

def cData35253 : TypedTerm cData35178 cData4 :=
  (.star cData35252)

def cData35254 : TypedTerm cData35178 cData4 :=
  (.mul cData35184 cData35253)

def cData35255 : TypedTerm cData35178 cData4 :=
  (.snd cData35251)

def cData35256 : TypedTerm cData35178 cData4 :=
  (.star cData35255)

def cData35257 : TypedTerm cData35178 cData4 :=
  (.mul cData35189 cData35256)

def cData35258 : TypedTerm cData35178 cData4 :=
  (.add cData35254 cData35257)

def cData35259 : TypedTerm cData35178 cData4 :=
  (.add cData35182 cData35258)

def cData35260 : TypedTerm cData35178 cData4 :=
  (.mul cData35259 cData35259)

def cData35261 : TypedTerm cData35178 cData4 :=
  (.mul cData35260 cData35259)

def cData35262 : TypedTerm cData35178 cData4 :=
  (.neg cData35258)

def cData35263 : TypedTerm cData35178 cData4 :=
  (.add cData35182 cData35262)

def cData35264 : TypedTerm cData35178 cData4 :=
  (.mul cData35263 cData35263)

def cData35265 : TypedTerm cData35178 cData4 :=
  (.mul cData35264 cData35263)

def cData35266 : TypedTerm cData35178 cData4 :=
  (.inv cData35265)

def cData35267 : TypedTerm cData35178 cData4 :=
  (.ite cData35181 cData35261 cData35266)

def cData35268 : TypedTerm cData35178 cData4 :=
  (.mul cData35180 cData35267)

def cData35269 : TypedTerm cData35176 cData4 :=
  (.sum cData35177 cData35268)

def cData35270 : TypedTerm cData35169 cData6 :=
  (.lam cData35269)

def cData35271 : TypedFormula cData35169 :=
  (.eq cData35212 cData35270)

def cData35272 : TypedFormula cData35169 :=
  (.imp cData35206 cData35271)

def cData35273 : TypedFormula cData35168 :=
  (.all cData16 cData35272)

def cData35274 : TypedFormula cData34338 :=
  (.all cData8 cData35273)

def cData35275 : TypedFormula cData34338 :=
  (.conj cData35167 cData35274)

def cData35276 : TypedFormula cData34338 :=
  (.conj cData35138 cData35275)

def cData35277 : TypedFormula cData34338 :=
  (.conj cData35135 cData35276)

def cData35278 : TypedFormula cData34338 :=
  (.conj cData35132 cData35277)

def cData35279 : TypedFormula cData34338 :=
  (.conj cData35071 cData35278)

def cData35280 : TypedFormula cData32704 :=
  (.ex cData5 cData35279)

def cData35281 : TypedFormula cData32704 :=
  (.conj cData35059 cData35280)

def cData35282 : TypedFormula cData32704 :=
  (.conj cData35044 cData35281)

def cData35283 : TypedTerm cData32704 cData4 :=
  (.fst cData34936)

def cData35284 : TypedTerm cData32704 cData4 :=
  (.mul cData34698 cData35283)

def cData35285 : TypedTerm cData32704 cData4 :=
  (.snd cData34936)

def cData35286 : TypedTerm cData32704 cData4 :=
  (.mul cData34701 cData35285)

def cData35287 : TypedTerm cData32704 cData4 :=
  (.add cData35284 cData35286)

def cData35288 : TypedFormula cData32704 :=
  (.eq cData35287 cData34704)

def cData35289 : TypedTerm cData32704 cData4 :=
  (.mul cData34697 cData35285)

def cData35290 : TypedTerm cData32704 cData4 :=
  (.mul cData34700 cData35283)

def cData35291 : TypedTerm cData32704 cData4 :=
  (.neg cData35290)

def cData35292 : TypedTerm cData32704 cData4 :=
  (.add cData35289 cData35291)

def cData35293 : TypedFormula cData32704 :=
  (.eq cData35292 cData34710)

def cData35294 : TypedFormula cData32704 :=
  (.conj cData35288 cData35293)

def cData35295 : TypedTerm cData34338 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData35296 : TypedFormula cData34338 :=
  (.eq cData34383 cData35295)

def cData35297 : TypedFormula cData34338 :=
  (.imp cData35071 cData35296)

def cData35298 : TypedFormula cData32704 :=
  (.all cData5 cData35297)

def cData35299 : TypedFormula cData32704 :=
  (.conj cData35294 cData35298)

def cData35300 : TypedFormula cData34809 :=
  (.ex cData16 cData34847)

def cData35301 : TypedFormula cData32704 :=
  (.all cData8 cData35300)

def cData35302 : TypedFormula cData32704 :=
  (.conj cData35301 cData35059)

def cData35303 : List (TypedFormula cData32704) :=
  [cData34980, cData34999, cData35028, cData35041, cData35282, cData35299, cData35302]

def cData35304 : TypedTerm cData32704 cData4 :=
  (.star cData32716)

def cData35305 : TypedTerm cData32704 cData4 :=
  (.mul cData32708 cData35304)

def cData35306 : TypedTerm cData32704 cData4 :=
  (.star cData32721)

def cData35307 : TypedTerm cData32704 cData4 :=
  (.mul cData32726 cData35306)

def cData35308 : TypedTerm cData32704 cData4 :=
  (.add cData35305 cData35307)

def cData35309 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData35308)

def cData35310 : TypedTerm cData32704 cData4 :=
  (.mul cData35309 cData35309)

def cData35311 : TypedTerm cData32704 cData4 :=
  (.mul cData35310 cData35309)

def cData35312 : TypedTerm cData32704 cData4 :=
  (.mul cData32744 cData32752)

def cData35313 : TypedTerm cData32704 cData4 :=
  (.mul cData32749 cData32755)

def cData35314 : TypedTerm cData32704 cData4 :=
  (.add cData35312 cData35313)

def cData35315 : TypedTerm cData32704 cData4 :=
  (.add cData32706 cData35314)

def cData35316 : TypedTerm cData32704 cData4 :=
  (.mul cData35315 cData35315)

def cData35317 : TypedTerm cData32704 cData4 :=
  (.mul cData35316 cData35315)

def cData35318 : TypedFormula cData32704 :=
  (.eq cData35311 cData35317)

def cData35319 : TypedFormula cData32704 :=
  (.imp cData35318 cData32865)

def cProof383 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.ite (.boolean true) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.boolean true) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))

theorem cAccepted383 : checkTyped inferRule cData32704 cData35303 cData35319 cProof383 = true :=
  by decide +kernel
end Concise.NativeJointCompositionalCertificate
