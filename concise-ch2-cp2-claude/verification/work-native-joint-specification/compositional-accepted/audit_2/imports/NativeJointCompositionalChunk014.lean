import NativeJointCompositionalChunk013

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData11049 : TypedTerm cData59 cData2 :=
  (.bound (.succ (.succ .zero)))

def cData11050 : Σ a, TypedTerm cData59 a :=
  ⟨.boolean, cData11049⟩

def cData11051 : Formula :=
  (.all (.prod (.arrow (.prod .scalar .scalar) (.arrow (.prod .scalar .scalar) .scalar)) (.prod .scalar (.prod (.prod .scalar .scalar) (.arrow .index (.arrow (.prod .scalar .scalar) .scalar))))) (.all (.prod .scalar .scalar) (.imp (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.imp (.conj (.eq (.fst (.bound 1)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 4) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 1)))) (.fst (.snd (.bound 1)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.fst (.snd (.snd (.bound 1))))))) .one))) (.imp (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.fst (.bound 0))))) (.fst (.snd (.bound 1))))) (.conj (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.conj (.conj (.eq (.fst (.bound 1)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 4) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 1)))) (.fst (.snd (.bound 1)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.fst (.snd (.snd (.bound 1))))))) .one))) (.ex (.prod .scalar .scalar) (.conj (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.fst (.bound 0))))) (.fst (.snd (.bound 2))))) (.conj (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0))))))))) (.conj (.eq (.fst (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0)))))))))))))) (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0)))))))))))))) (.conj (.eq (.fst (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))))))))))) (.fst (.snd (.bound 2)))) (.conj (.eq (.fst (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0)))))))))))))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))))) (.all .index (.all (.list (.prod .scalar (.prod .scalar .scalar))) (.imp (.eq (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))) (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 6)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 6)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 4))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.fst (.snd (.snd (.bound 4)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.fst (.snd (.snd (.bound 4))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.fst (.snd (.snd (.bound 4)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.fst (.snd (.snd (.bound 4)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 6)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))))))))))))))))))))))))))

def cProof224 : P :=
  (.allElim .boolean cData11051 cData10509 cProof223)

theorem cAccepted224 : checkTyped inferRule cData59 cData1329 cData4239 cProof224 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData59 cData1329 .boolean cData11051 cData10509 cData4239 cData5027 cData11050 cData11049 cProof223 (by rfl) (by rfl) (by rfl) cAccepted223 (by rfl))

def cData11052 : Σ a, TypedTerm cData59 a :=
  ⟨(.prod (.arrow (.prod .scalar .scalar) (.arrow (.prod .scalar .scalar) .scalar)) (.prod .scalar (.prod (.prod .scalar .scalar) (.arrow .index (.arrow (.prod .scalar .scalar) .scalar))))), cData771⟩

def cData11053 : Formula :=
  (.all (.prod .scalar .scalar) (.imp (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.imp (.conj (.eq (.fst (.bound 1)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 1)))) (.fst (.snd (.bound 1)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.fst (.snd (.snd (.bound 1))))))) .one))) (.imp (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.fst (.bound 0))))) (.fst (.snd (.bound 1))))) (.conj (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.conj (.conj (.eq (.fst (.bound 1)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 1)))) (.fst (.snd (.bound 1)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.fst (.snd (.snd (.bound 1))))))) .one))) (.ex (.prod .scalar .scalar) (.conj (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.fst (.bound 0))))) (.fst (.snd (.bound 2))))) (.conj (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0))))))))) (.conj (.eq (.fst (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0)))))))))))))) (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0)))))))))))))) (.conj (.eq (.fst (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))))))))))) (.fst (.snd (.bound 2)))) (.conj (.eq (.fst (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 4)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 2))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0)))))))))))))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 2))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 2))))))))))) (.snd (.fst (.snd (.snd (.bound 2))))))))) (.all .index (.all (.list (.prod .scalar (.prod .scalar .scalar))) (.imp (.eq (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 9) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))) (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 6)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 6)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 4))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.fst (.snd (.snd (.bound 4)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.fst (.snd (.snd (.bound 4))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.fst (.snd (.snd (.bound 4)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.fst (.snd (.snd (.bound 4)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 6)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 9) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0))))))))))))))))))))))))))))))))))

def cProof225 : P :=
  (.allElim (.prod (.arrow (.prod .scalar .scalar) (.arrow (.prod .scalar .scalar) .scalar)) (.prod .scalar (.prod (.prod .scalar .scalar) (.arrow .index (.arrow (.prod .scalar .scalar) .scalar))))) cData11053 cData10583 cProof224)

theorem cAccepted225 : checkTyped inferRule cData59 cData1329 cData3452 cProof225 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData59 cData1329 (.prod (.arrow (.prod .scalar .scalar) (.arrow (.prod .scalar .scalar) .scalar)) (.prod .scalar (.prod (.prod .scalar .scalar) (.arrow .index (.arrow (.prod .scalar .scalar) .scalar))))) cData11053 cData10583 cData3452 cData4238 cData11052 cData771 cProof224 (by rfl) (by rfl) (by rfl) cAccepted224 (by rfl))

def cData11054 : Σ a, TypedTerm cData59 a :=
  ⟨(.prod .scalar .scalar), cData777⟩

def cData11055 : Formula :=
  (.imp (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.bound 4)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.imp (.conj (.eq (.fst (.bound 2)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 5) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 2)))) (.fst (.snd (.bound 2)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.fst (.snd (.snd (.bound 2))))))) .one))) (.imp (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.fst (.bound 0))))) (.fst (.snd (.bound 2))))) (.conj (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 6)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 6)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 4))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.fst (.snd (.snd (.bound 4)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.fst (.snd (.snd (.bound 4))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.fst (.snd (.snd (.bound 4)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.fst (.snd (.snd (.bound 4)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 6)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 6)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))) (.conj (.conj (.eq (.fst (.bound 2)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 5) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 2)))) (.fst (.snd (.bound 2)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.fst (.snd (.snd (.bound 2)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.fst (.snd (.snd (.bound 2))))))) .one))) (.ex (.prod .scalar .scalar) (.conj (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 3)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 3)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.fst (.bound 0))))) (.fst (.snd (.bound 3))))) (.conj (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0))))))))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0))))))))) (.conj (.eq (.fst (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))) (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))) (.conj (.eq (.fst (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0))))))))))))))) (.fst (.snd (.bound 3)))) (.conj (.eq (.fst (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 1)))) (.neg (.mul (.fst (.bound 1)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 1)))) (.neg (.mul (.snd (.bound 1)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))))) (.all .index (.all (.list (.prod .scalar (.prod .scalar .scalar))) (.imp (.eq (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))) (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 7)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 7)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 5))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.fst (.snd (.snd (.bound 5)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.fst (.snd (.snd (.bound 5))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.fst (.snd (.snd (.bound 5)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.fst (.snd (.snd (.bound 5)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 7)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 7)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 7))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 7))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 7))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 7))))))))))) (.snd (.snd (.bound 0)))))))))))))))))))))))))))))))))

def cProof226 : P :=
  (.allElim (.prod .scalar .scalar) cData11055 cData5533 cProof225)

theorem cAccepted226 : checkTyped inferRule cData59 cData1329 cData2785 cProof226 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData59 cData1329 (.prod .scalar .scalar) cData11055 cData5533 cData2785 cData3451 cData11054 cData777 cProof225 (by rfl) (by rfl) (by rfl) cAccepted225 (by rfl))

def cProof227 : P :=
  (.hyp 1)

theorem cAccepted227 : checkTyped inferRule cData59 cData1329 cData1030 cProof227 = true :=
  by decide +kernel

def cData11056 : Formula :=
  (.conj (.eq (.fst (.bound 1)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 4) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 1)))) (.fst (.snd (.bound 1)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.fst (.snd (.snd (.bound 1))))))) .one)))

def cProof228 : P :=
  (.conjLeft cData11056 cProof227)

theorem cAccepted228 : checkTyped inferRule cData59 cData1329 cData992 cProof228 = true :=
  (NativeJointStructuralComposition.conjLeft inferRule cData59 cData1329 cData992 cData1029 cData11056 cProof227 (by rfl) cAccepted227)

def cData11057 : Formula :=
  (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))))

def cProof229 : P :=
  (.impElim cData11057 cProof226 cProof228)

theorem cAccepted229 : checkTyped inferRule cData59 cData1329 cData2784 cProof229 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData59 cData1329 cData2784 cData992 cData11057 cProof226 cProof228 (by rfl) cAccepted226 cAccepted228)

def cProof230 : P :=
  (.hyp 1)

theorem cAccepted230 : checkTyped inferRule cData59 cData1329 cData1030 cProof230 = true :=
  by decide +kernel

def cProof231 : P :=
  (.conjRight cData11057 cProof230)

theorem cAccepted231 : checkTyped inferRule cData59 cData1329 cData1029 cProof231 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData59 cData1329 cData1029 cData992 cData11057 cProof230 (by rfl) cAccepted230)

def cProof232 : P :=
  (.impElim cData11056 cProof229 cProof231)

theorem cAccepted232 : checkTyped inferRule cData59 cData1329 cData2783 cProof232 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData59 cData1329 cData2783 cData1029 cData11056 cProof229 cProof231 (by rfl) cAccepted229 cAccepted231)

def cProof233 : P :=
  (.hyp 0)

theorem cAccepted233 : checkTyped inferRule cData59 cData1329 cData817 cProof233 = true :=
  by decide +kernel

def cData11058 : Formula :=
  (.all (.prod .scalar .scalar) (.imp (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 2)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 2)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 2))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 2))))) (.fst (.bound 0))))) (.fst (.snd (.bound 2))))) (.eq (.bound 0) (.bound 1))))

def cProof234 : P :=
  (.conjLeft cData11058 cProof233)

theorem cAccepted234 : checkTyped inferRule cData59 cData1329 cData793 cProof234 = true :=
  (NativeJointStructuralComposition.conjLeft inferRule cData59 cData1329 cData793 cData816 cData11058 cProof233 (by rfl) cAccepted233)

def cData11059 : Formula :=
  (.conj (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 1)))))) (.fst (.bound 0))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 1)))))) (.snd (.bound 0)))) .zero) (.eq (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.snd (.bound 0))) (.neg (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.fst (.bound 0))))) (.fst (.snd (.bound 1)))))

def cProof235 : P :=
  (.impElim cData11059 cProof232 cProof234)

theorem cAccepted235 : checkTyped inferRule cData59 cData1329 cData2638 cProof235 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData59 cData1329 cData2638 cData793 cData11059 cProof232 cProof234 (by rfl) cAccepted232 cAccepted234)

def cData11060 : TypedTerm cData1330 cData4 :=
  (.mul cData1411 cData2692)

def cData11061 : TypedTerm cData1330 cData4 :=
  (.mul cData1414 cData2698)

def cData11062 : TypedTerm cData1330 cData4 :=
  (.add cData11060 cData11061)

def cData11063 : TypedTerm cData1330 cData4 :=
  .zero

def cData11064 : TypedFormula cData1330 :=
  (.eq cData11062 cData11063)

def cData11065 : TypedTerm cData1330 cData4 :=
  (.mul cData1410 cData2698)

def cData11066 : TypedTerm cData1330 cData4 :=
  (.mul cData1413 cData2692)

def cData11067 : TypedTerm cData1330 cData4 :=
  (.neg cData11066)

def cData11068 : TypedTerm cData1330 cData4 :=
  (.add cData11065 cData11067)

def cData11069 : TypedFormula cData1330 :=
  (.eq cData11068 cData1403)

def cData11070 : TypedFormula cData1330 :=
  (.conj cData11064 cData11069)

def cData11071 : TypedTerm cData1375 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData11072 : TypedFormula cData1375 :=
  (.eq cData1426 cData11071)

def cData11073 : TypedFormula cData1375 :=
  (.imp cData1442 cData11072)

def cData11074 : TypedFormula cData1330 :=
  (.all cData5 cData11073)

def cData11075 : TypedFormula cData1330 :=
  (.conj cData11070 cData11074)

def cData11076 : TypedTerm cData1332 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11077 : TypedTerm cData1332 cData11 :=
  (.snd cData11076)

def cData11078 : TypedTerm cData1332 cData10 :=
  (.snd cData11077)

def cData11079 : TypedTerm cData1332 cData9 :=
  (.snd cData11078)

def cData11080 : TypedTerm cData1332 cData6 :=
  (.app cData11079 cData1338)

def cData11081 : TypedFormula cData1332 :=
  (.eq cData11080 cData1369)

def cData11082 : TypedFormula cData1331 :=
  (.ex cData16 cData11081)

def cData11083 : TypedFormula cData1330 :=
  (.all cData8 cData11082)

def cData11084 : TypedFormula cData1330 :=
  (.conj cData11083 cData1419)

def cData11085 : List (TypedFormula cData1330) :=
  [cData11075, cData11084]

def cData11086 : List (TypedFormula cData1330) :=
  [cData1655, cData11075, cData11084]

def cData11087 : List Ty :=
  [cData5, cData5, cData16, cData8, cData105, cData5, cData12, cData2]

def cData11088 : TypedTerm cData11087 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData11089 : TypedTerm cData11087 cData7 :=
  (.fst cData11088)

def cData11090 : TypedTerm cData11087 cData11 :=
  (.snd cData11088)

def cData11091 : TypedTerm cData11087 cData10 :=
  (.snd cData11090)

def cData11092 : TypedTerm cData11087 cData5 :=
  (.fst cData11091)

def cData11093 : TypedTerm cData11087 cData4 :=
  (.fst cData11092)

def cData11094 : TypedTerm cData11087 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData11095 : TypedTerm cData11087 cData4 :=
  (.fst cData11094)

def cData11096 : TypedTerm cData11087 cData4 :=
  (.star cData11095)

def cData11097 : TypedTerm cData11087 cData4 :=
  (.mul cData11093 cData11096)

def cData11098 : TypedTerm cData11087 cData4 :=
  (.star cData11093)

def cData11099 : TypedTerm cData11087 cData4 :=
  (.mul cData11095 cData11098)

def cData11100 : TypedTerm cData11087 cData4 :=
  (.neg cData11099)

def cData11101 : TypedTerm cData11087 cData4 :=
  (.add cData11097 cData11100)

def cData11102 : TypedTerm cData11087 cData4 :=
  (.snd cData11092)

def cData11103 : TypedTerm cData11087 cData4 :=
  (.snd cData11094)

def cData11104 : TypedTerm cData11087 cData4 :=
  (.star cData11103)

def cData11105 : TypedTerm cData11087 cData4 :=
  (.mul cData11102 cData11104)

def cData11106 : TypedTerm cData11087 cData4 :=
  (.star cData11102)

def cData11107 : TypedTerm cData11087 cData4 :=
  (.mul cData11103 cData11106)

def cData11108 : TypedTerm cData11087 cData4 :=
  (.neg cData11107)

def cData11109 : TypedTerm cData11087 cData4 :=
  (.add cData11105 cData11108)

def cData11110 : TypedTerm cData11087 cData4 :=
  (.add cData11101 cData11109)

def cData11111 : TypedTerm cData11087 cData4 :=
  (.add cData11101 cData11110)

def cData11112 : TypedTerm cData11087 cData5 :=
  (.bound (.succ .zero))

def cData11113 : TypedTerm cData11087 cData4 :=
  (.fst cData11112)

def cData11114 : TypedTerm cData11087 cData4 :=
  (.mul cData11111 cData11113)

def cData11115 : TypedTerm cData11087 cData4 :=
  (.mul cData11093 cData11104)

def cData11116 : TypedTerm cData11087 cData4 :=
  (.mul cData11095 cData11106)

def cData11117 : TypedTerm cData11087 cData4 :=
  (.neg cData11116)

def cData11118 : TypedTerm cData11087 cData4 :=
  (.add cData11115 cData11117)

def cData11119 : TypedTerm cData11087 cData4 :=
  (.snd cData11112)

def cData11120 : TypedTerm cData11087 cData4 :=
  (.mul cData11118 cData11119)

def cData11121 : TypedTerm cData11087 cData4 :=
  (.add cData11114 cData11120)

def cData11122 : TypedTerm cData11087 cData4 :=
  (.mul cData11102 cData11096)

def cData11123 : TypedTerm cData11087 cData4 :=
  (.mul cData11103 cData11098)

def cData11124 : TypedTerm cData11087 cData4 :=
  (.neg cData11123)

def cData11125 : TypedTerm cData11087 cData4 :=
  (.add cData11122 cData11124)

def cData11126 : TypedTerm cData11087 cData4 :=
  (.mul cData11125 cData11113)

def cData11127 : TypedTerm cData11087 cData4 :=
  (.add cData11109 cData11110)

def cData11128 : TypedTerm cData11087 cData4 :=
  (.mul cData11127 cData11119)

def cData11129 : TypedTerm cData11087 cData4 :=
  (.add cData11126 cData11128)

def cData11130 : TypedTerm cData11087 cData5 :=
  (.pair cData11121 cData11129)

def cData11131 : TypedTerm cData11087 cData6 :=
  (.app cData11089 cData11130)

def cData11132 : TypedTerm cData11087 cData5 :=
  (.bound .zero)

def cData11133 : TypedTerm cData11087 cData4 :=
  (.fst cData11132)

def cData11134 : TypedTerm cData11087 cData4 :=
  (.mul cData11111 cData11133)

def cData11135 : TypedTerm cData11087 cData4 :=
  (.snd cData11132)

def cData11136 : TypedTerm cData11087 cData4 :=
  (.mul cData11118 cData11135)

def cData11137 : TypedTerm cData11087 cData4 :=
  (.add cData11134 cData11136)

def cData11138 : TypedTerm cData11087 cData4 :=
  (.mul cData11125 cData11133)

def cData11139 : TypedTerm cData11087 cData4 :=
  (.mul cData11127 cData11135)

def cData11140 : TypedTerm cData11087 cData4 :=
  (.add cData11138 cData11139)

def cData11141 : TypedTerm cData11087 cData5 :=
  (.pair cData11137 cData11140)

def cData11142 : TypedTerm cData11087 cData4 :=
  (.app cData11131 cData11141)

def cData11143 : TypedTerm cData1340 cData6 :=
  (.lam cData11142)

def cData11144 : TypedTerm cData1332 cData7 :=
  (.lam cData11143)

def cData11145 : TypedTerm cData1332 cData4 :=
  (.fst cData11077)

def cData11146 : TypedTerm cData1332 cData5 :=
  (.fst cData11078)

def cData11147 : TypedTerm cData1332 cData4 :=
  (.fst cData11146)

def cData11148 : TypedTerm cData1332 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData11149 : TypedTerm cData1332 cData4 :=
  (.fst cData11148)

def cData11150 : TypedTerm cData1332 cData4 :=
  (.star cData11149)

def cData11151 : TypedTerm cData1332 cData4 :=
  (.mul cData11147 cData11150)

def cData11152 : TypedTerm cData1332 cData4 :=
  (.star cData11147)

def cData11153 : TypedTerm cData1332 cData4 :=
  (.mul cData11149 cData11152)

def cData11154 : TypedTerm cData1332 cData4 :=
  (.neg cData11153)

def cData11155 : TypedTerm cData1332 cData4 :=
  (.add cData11151 cData11154)

def cData11156 : TypedTerm cData1332 cData4 :=
  (.snd cData11146)

def cData11157 : TypedTerm cData1332 cData4 :=
  (.snd cData11148)

def cData11158 : TypedTerm cData1332 cData4 :=
  (.star cData11157)

def cData11159 : TypedTerm cData1332 cData4 :=
  (.mul cData11156 cData11158)

def cData11160 : TypedTerm cData1332 cData4 :=
  (.star cData11156)

def cData11161 : TypedTerm cData1332 cData4 :=
  (.mul cData11157 cData11160)

def cData11162 : TypedTerm cData1332 cData4 :=
  (.neg cData11161)

def cData11163 : TypedTerm cData1332 cData4 :=
  (.add cData11159 cData11162)

def cData11164 : TypedTerm cData1332 cData4 :=
  (.add cData11155 cData11163)

def cData11165 : TypedTerm cData1332 cData4 :=
  (.add cData11155 cData11164)

def cData11166 : TypedTerm cData1332 cData4 :=
  (.mul cData11165 cData11147)

def cData11167 : TypedTerm cData1332 cData4 :=
  (.mul cData11147 cData11158)

def cData11168 : TypedTerm cData1332 cData4 :=
  (.mul cData11149 cData11160)

def cData11169 : TypedTerm cData1332 cData4 :=
  (.neg cData11168)

def cData11170 : TypedTerm cData1332 cData4 :=
  (.add cData11167 cData11169)

def cData11171 : TypedTerm cData1332 cData4 :=
  (.mul cData11170 cData11156)

def cData11172 : TypedTerm cData1332 cData4 :=
  (.add cData11166 cData11171)

def cData11173 : TypedTerm cData1332 cData4 :=
  (.mul cData11156 cData11150)

def cData11174 : TypedTerm cData1332 cData4 :=
  (.mul cData11157 cData11152)

def cData11175 : TypedTerm cData1332 cData4 :=
  (.neg cData11174)

def cData11176 : TypedTerm cData1332 cData4 :=
  (.add cData11173 cData11175)

def cData11177 : TypedTerm cData1332 cData4 :=
  (.mul cData11176 cData11147)

def cData11178 : TypedTerm cData1332 cData4 :=
  (.add cData11163 cData11164)

def cData11179 : TypedTerm cData1332 cData4 :=
  (.mul cData11178 cData11156)

def cData11180 : TypedTerm cData1332 cData4 :=
  (.add cData11177 cData11179)

def cData11181 : TypedTerm cData1332 cData5 :=
  (.pair cData11172 cData11180)

def cData11182 : List Ty :=
  [cData8, cData16, cData8, cData105, cData5, cData12, cData2]

def cData11183 : List Ty :=
  [cData5, cData8, cData16, cData8, cData105, cData5, cData12, cData2]

def cData11184 : TypedTerm cData11183 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData11185 : TypedTerm cData11183 cData11 :=
  (.snd cData11184)

def cData11186 : TypedTerm cData11183 cData10 :=
  (.snd cData11185)

def cData11187 : TypedTerm cData11183 cData9 :=
  (.snd cData11186)

def cData11188 : TypedTerm cData11183 cData8 :=
  (.bound (.succ .zero))

def cData11189 : TypedTerm cData11183 cData6 :=
  (.app cData11187 cData11188)

def cData11190 : TypedTerm cData11183 cData5 :=
  (.fst cData11186)

def cData11191 : TypedTerm cData11183 cData4 :=
  (.fst cData11190)

def cData11192 : TypedTerm cData11183 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData11193 : TypedTerm cData11183 cData4 :=
  (.fst cData11192)

def cData11194 : TypedTerm cData11183 cData4 :=
  (.star cData11193)

def cData11195 : TypedTerm cData11183 cData4 :=
  (.mul cData11191 cData11194)

def cData11196 : TypedTerm cData11183 cData4 :=
  (.star cData11191)

def cData11197 : TypedTerm cData11183 cData4 :=
  (.mul cData11193 cData11196)

def cData11198 : TypedTerm cData11183 cData4 :=
  (.neg cData11197)

def cData11199 : TypedTerm cData11183 cData4 :=
  (.add cData11195 cData11198)

def cData11200 : TypedTerm cData11183 cData4 :=
  (.snd cData11190)

def cData11201 : TypedTerm cData11183 cData4 :=
  (.snd cData11192)

def cData11202 : TypedTerm cData11183 cData4 :=
  (.star cData11201)

def cData11203 : TypedTerm cData11183 cData4 :=
  (.mul cData11200 cData11202)

def cData11204 : TypedTerm cData11183 cData4 :=
  (.star cData11200)

def cData11205 : TypedTerm cData11183 cData4 :=
  (.mul cData11201 cData11204)

def cData11206 : TypedTerm cData11183 cData4 :=
  (.neg cData11205)

def cData11207 : TypedTerm cData11183 cData4 :=
  (.add cData11203 cData11206)

def cData11208 : TypedTerm cData11183 cData4 :=
  (.add cData11199 cData11207)

def cData11209 : TypedTerm cData11183 cData4 :=
  (.add cData11199 cData11208)

def cData11210 : TypedTerm cData11183 cData4 :=
  (.star cData11209)

def cData11211 : TypedTerm cData11183 cData5 :=
  (.bound .zero)

def cData11212 : TypedTerm cData11183 cData4 :=
  (.fst cData11211)

def cData11213 : TypedTerm cData11183 cData4 :=
  (.mul cData11210 cData11212)

def cData11214 : TypedTerm cData11183 cData4 :=
  (.mul cData11200 cData11194)

def cData11215 : TypedTerm cData11183 cData4 :=
  (.mul cData11201 cData11196)

def cData11216 : TypedTerm cData11183 cData4 :=
  (.neg cData11215)

def cData11217 : TypedTerm cData11183 cData4 :=
  (.add cData11214 cData11216)

def cData11218 : TypedTerm cData11183 cData4 :=
  (.star cData11217)

def cData11219 : TypedTerm cData11183 cData4 :=
  (.snd cData11211)

def cData11220 : TypedTerm cData11183 cData4 :=
  (.mul cData11218 cData11219)

def cData11221 : TypedTerm cData11183 cData4 :=
  (.add cData11213 cData11220)

def cData11222 : TypedTerm cData11183 cData4 :=
  (.mul cData11191 cData11202)

def cData11223 : TypedTerm cData11183 cData4 :=
  (.mul cData11193 cData11204)

def cData11224 : TypedTerm cData11183 cData4 :=
  (.neg cData11223)

def cData11225 : TypedTerm cData11183 cData4 :=
  (.add cData11222 cData11224)

def cData11226 : TypedTerm cData11183 cData4 :=
  (.star cData11225)

def cData11227 : TypedTerm cData11183 cData4 :=
  (.mul cData11226 cData11212)

def cData11228 : TypedTerm cData11183 cData4 :=
  (.add cData11207 cData11208)

def cData11229 : TypedTerm cData11183 cData4 :=
  (.star cData11228)

def cData11230 : TypedTerm cData11183 cData4 :=
  (.mul cData11229 cData11219)

def cData11231 : TypedTerm cData11183 cData4 :=
  (.add cData11227 cData11230)

def cData11232 : TypedTerm cData11183 cData5 :=
  (.pair cData11221 cData11231)

def cData11233 : TypedTerm cData11183 cData4 :=
  (.app cData11189 cData11232)

def cData11234 : TypedTerm cData11182 cData6 :=
  (.lam cData11233)

def cData11235 : TypedTerm cData1332 cData9 :=
  (.lam cData11234)

def cData11236 : TypedTerm cData1332 cData10 :=
  (.pair cData11181 cData11235)

def cData11237 : TypedTerm cData1332 cData11 :=
  (.pair cData11145 cData11236)

def cData11238 : TypedTerm cData1332 cData12 :=
  (.pair cData11144 cData11237)

def cData11239 : TypedTerm cData1332 cData105 :=
  (.pair cData11144 cData11238)

def cData11240 : TypedTerm cData1332 cData12 :=
  (.snd cData11239)

def cData11241 : TypedTerm cData1332 cData11 :=
  (.snd cData11240)

def cData11242 : TypedTerm cData1332 cData10 :=
  (.snd cData11241)

def cData11243 : TypedTerm cData1332 cData9 :=
  (.snd cData11242)

def cData11244 : TypedTerm cData1332 cData6 :=
  (.app cData11243 cData1338)

def cData11245 : TypedFormula cData1332 :=
  (.eq cData11244 cData1369)

def cData11246 : TypedFormula cData1331 :=
  (.ex cData16 cData11245)

def cData11247 : TypedFormula cData1330 :=
  (.all cData8 cData11246)

def cData11248 : TypedTerm cData1445 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11249 : TypedTerm cData1445 cData4 :=
  (.fst cData11248)

def cData11250 : TypedTerm cData1445 cData4 :=
  (.star cData11249)

def cData11251 : TypedTerm cData1445 cData4 :=
  (.mul cData1451 cData11250)

def cData11252 : TypedTerm cData1445 cData4 :=
  (.mul cData11249 cData1456)

def cData11253 : TypedTerm cData1445 cData4 :=
  (.neg cData11252)

def cData11254 : TypedTerm cData1445 cData4 :=
  (.add cData11251 cData11253)

def cData11255 : TypedTerm cData1445 cData4 :=
  (.snd cData11248)

def cData11256 : TypedTerm cData1445 cData4 :=
  (.star cData11255)

def cData11257 : TypedTerm cData1445 cData4 :=
  (.mul cData1460 cData11256)

def cData11258 : TypedTerm cData1445 cData4 :=
  (.mul cData11255 cData1464)

def cData11259 : TypedTerm cData1445 cData4 :=
  (.neg cData11258)

def cData11260 : TypedTerm cData1445 cData4 :=
  (.add cData11257 cData11259)

def cData11261 : TypedTerm cData1445 cData4 :=
  (.add cData11254 cData11260)

def cData11262 : TypedTerm cData1445 cData4 :=
  (.add cData11254 cData11261)

def cData11263 : TypedTerm cData1445 cData4 :=
  (.mul cData11262 cData1471)

def cData11264 : TypedTerm cData1445 cData4 :=
  (.mul cData1451 cData11256)

def cData11265 : TypedTerm cData1445 cData4 :=
  (.mul cData11249 cData1464)

def cData11266 : TypedTerm cData1445 cData4 :=
  (.neg cData11265)

def cData11267 : TypedTerm cData1445 cData4 :=
  (.add cData11264 cData11266)

def cData11268 : TypedTerm cData1445 cData4 :=
  (.mul cData11267 cData1477)

def cData11269 : TypedTerm cData1445 cData4 :=
  (.add cData11263 cData11268)

def cData11270 : TypedTerm cData1445 cData4 :=
  (.mul cData1460 cData11250)

def cData11271 : TypedTerm cData1445 cData4 :=
  (.mul cData11255 cData1456)

def cData11272 : TypedTerm cData1445 cData4 :=
  (.neg cData11271)

def cData11273 : TypedTerm cData1445 cData4 :=
  (.add cData11270 cData11272)

def cData11274 : TypedTerm cData1445 cData4 :=
  (.mul cData11273 cData1471)

def cData11275 : TypedTerm cData1445 cData4 :=
  (.add cData11260 cData11261)

def cData11276 : TypedTerm cData1445 cData4 :=
  (.mul cData11275 cData1477)

def cData11277 : TypedTerm cData1445 cData4 :=
  (.add cData11274 cData11276)

def cData11278 : TypedTerm cData1445 cData5 :=
  (.pair cData11269 cData11277)

def cData11279 : TypedTerm cData1445 cData6 :=
  (.app cData1447 cData11278)

def cData11280 : TypedTerm cData1445 cData4 :=
  (.mul cData11262 cData1491)

def cData11281 : TypedTerm cData1445 cData4 :=
  (.mul cData11267 cData1493)

def cData11282 : TypedTerm cData1445 cData4 :=
  (.add cData11280 cData11281)

def cData11283 : TypedTerm cData1445 cData4 :=
  (.mul cData11273 cData1491)

def cData11284 : TypedTerm cData1445 cData4 :=
  (.mul cData11275 cData1493)

def cData11285 : TypedTerm cData1445 cData4 :=
  (.add cData11283 cData11284)

def cData11286 : TypedTerm cData1445 cData5 :=
  (.pair cData11282 cData11285)

def cData11287 : TypedTerm cData1445 cData4 :=
  (.app cData11279 cData11286)

def cData11288 : TypedTerm cData1376 cData6 :=
  (.lam cData11287)

def cData11289 : TypedTerm cData1375 cData7 :=
  (.lam cData11288)

def cData11290 : TypedTerm cData1375 cData4 :=
  (.fst cData11071)

def cData11291 : TypedTerm cData1375 cData4 :=
  (.star cData11290)

def cData11292 : TypedTerm cData1375 cData4 :=
  (.mul cData1424 cData11291)

def cData11293 : TypedTerm cData1375 cData4 :=
  (.mul cData11290 cData1425)

def cData11294 : TypedTerm cData1375 cData4 :=
  (.neg cData11293)

def cData11295 : TypedTerm cData1375 cData4 :=
  (.add cData11292 cData11294)

def cData11296 : TypedTerm cData1375 cData4 :=
  (.snd cData11071)

def cData11297 : TypedTerm cData1375 cData4 :=
  (.star cData11296)

def cData11298 : TypedTerm cData1375 cData4 :=
  (.mul cData1429 cData11297)

def cData11299 : TypedTerm cData1375 cData4 :=
  (.mul cData11296 cData1430)

def cData11300 : TypedTerm cData1375 cData4 :=
  (.neg cData11299)

def cData11301 : TypedTerm cData1375 cData4 :=
  (.add cData11298 cData11300)

def cData11302 : TypedTerm cData1375 cData4 :=
  (.add cData11295 cData11301)

def cData11303 : TypedTerm cData1375 cData4 :=
  (.add cData11295 cData11302)

def cData11304 : TypedTerm cData1375 cData4 :=
  (.mul cData11303 cData1424)

def cData11305 : TypedTerm cData1375 cData4 :=
  (.mul cData1424 cData11297)

def cData11306 : TypedTerm cData1375 cData4 :=
  (.mul cData11290 cData1430)

def cData11307 : TypedTerm cData1375 cData4 :=
  (.neg cData11306)

def cData11308 : TypedTerm cData1375 cData4 :=
  (.add cData11305 cData11307)

def cData11309 : TypedTerm cData1375 cData4 :=
  (.mul cData11308 cData1429)

def cData11310 : TypedTerm cData1375 cData4 :=
  (.add cData11304 cData11309)

def cData11311 : TypedTerm cData1375 cData4 :=
  (.mul cData1429 cData11291)

def cData11312 : TypedTerm cData1375 cData4 :=
  (.mul cData11296 cData1425)

def cData11313 : TypedTerm cData1375 cData4 :=
  (.neg cData11312)

def cData11314 : TypedTerm cData1375 cData4 :=
  (.add cData11311 cData11313)

def cData11315 : TypedTerm cData1375 cData4 :=
  (.mul cData11314 cData1424)

def cData11316 : TypedTerm cData1375 cData4 :=
  (.add cData11301 cData11302)

def cData11317 : TypedTerm cData1375 cData4 :=
  (.mul cData11316 cData1429)

def cData11318 : TypedTerm cData1375 cData4 :=
  (.add cData11315 cData11317)

def cData11319 : TypedTerm cData1375 cData5 :=
  (.pair cData11310 cData11318)

def cData11320 : List Ty :=
  [cData5, cData8, cData5, cData105, cData5, cData12, cData2]

def cData11321 : TypedTerm cData11320 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData11322 : TypedTerm cData11320 cData11 :=
  (.snd cData11321)

def cData11323 : TypedTerm cData11320 cData10 :=
  (.snd cData11322)

def cData11324 : TypedTerm cData11320 cData9 :=
  (.snd cData11323)

def cData11325 : TypedTerm cData11320 cData8 :=
  (.bound (.succ .zero))

def cData11326 : TypedTerm cData11320 cData6 :=
  (.app cData11324 cData11325)

def cData11327 : TypedTerm cData11320 cData5 :=
  (.fst cData11323)

def cData11328 : TypedTerm cData11320 cData4 :=
  (.fst cData11327)

def cData11329 : TypedTerm cData11320 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11330 : TypedTerm cData11320 cData4 :=
  (.fst cData11329)

def cData11331 : TypedTerm cData11320 cData4 :=
  (.star cData11330)

def cData11332 : TypedTerm cData11320 cData4 :=
  (.mul cData11328 cData11331)

def cData11333 : TypedTerm cData11320 cData4 :=
  (.star cData11328)

def cData11334 : TypedTerm cData11320 cData4 :=
  (.mul cData11330 cData11333)

def cData11335 : TypedTerm cData11320 cData4 :=
  (.neg cData11334)

def cData11336 : TypedTerm cData11320 cData4 :=
  (.add cData11332 cData11335)

def cData11337 : TypedTerm cData11320 cData4 :=
  (.snd cData11327)

def cData11338 : TypedTerm cData11320 cData4 :=
  (.snd cData11329)

def cData11339 : TypedTerm cData11320 cData4 :=
  (.star cData11338)

def cData11340 : TypedTerm cData11320 cData4 :=
  (.mul cData11337 cData11339)

def cData11341 : TypedTerm cData11320 cData4 :=
  (.star cData11337)

def cData11342 : TypedTerm cData11320 cData4 :=
  (.mul cData11338 cData11341)

def cData11343 : TypedTerm cData11320 cData4 :=
  (.neg cData11342)

def cData11344 : TypedTerm cData11320 cData4 :=
  (.add cData11340 cData11343)

def cData11345 : TypedTerm cData11320 cData4 :=
  (.add cData11336 cData11344)

def cData11346 : TypedTerm cData11320 cData4 :=
  (.add cData11336 cData11345)

def cData11347 : TypedTerm cData11320 cData4 :=
  (.star cData11346)

def cData11348 : TypedTerm cData11320 cData5 :=
  (.bound .zero)

def cData11349 : TypedTerm cData11320 cData4 :=
  (.fst cData11348)

def cData11350 : TypedTerm cData11320 cData4 :=
  (.mul cData11347 cData11349)

def cData11351 : TypedTerm cData11320 cData4 :=
  (.mul cData11337 cData11331)

def cData11352 : TypedTerm cData11320 cData4 :=
  (.mul cData11338 cData11333)

def cData11353 : TypedTerm cData11320 cData4 :=
  (.neg cData11352)

def cData11354 : TypedTerm cData11320 cData4 :=
  (.add cData11351 cData11353)

def cData11355 : TypedTerm cData11320 cData4 :=
  (.star cData11354)

def cData11356 : TypedTerm cData11320 cData4 :=
  (.snd cData11348)

def cData11357 : TypedTerm cData11320 cData4 :=
  (.mul cData11355 cData11356)

def cData11358 : TypedTerm cData11320 cData4 :=
  (.add cData11350 cData11357)

def cData11359 : TypedTerm cData11320 cData4 :=
  (.mul cData11328 cData11339)

def cData11360 : TypedTerm cData11320 cData4 :=
  (.mul cData11330 cData11341)

def cData11361 : TypedTerm cData11320 cData4 :=
  (.neg cData11360)

def cData11362 : TypedTerm cData11320 cData4 :=
  (.add cData11359 cData11361)

def cData11363 : TypedTerm cData11320 cData4 :=
  (.star cData11362)

def cData11364 : TypedTerm cData11320 cData4 :=
  (.mul cData11363 cData11349)

def cData11365 : TypedTerm cData11320 cData4 :=
  (.add cData11344 cData11345)

def cData11366 : TypedTerm cData11320 cData4 :=
  (.star cData11365)

def cData11367 : TypedTerm cData11320 cData4 :=
  (.mul cData11366 cData11356)

def cData11368 : TypedTerm cData11320 cData4 :=
  (.add cData11364 cData11367)

def cData11369 : TypedTerm cData11320 cData5 :=
  (.pair cData11358 cData11368)

def cData11370 : TypedTerm cData11320 cData4 :=
  (.app cData11326 cData11369)

def cData11371 : TypedTerm cData1541 cData6 :=
  (.lam cData11370)

def cData11372 : TypedTerm cData1375 cData9 :=
  (.lam cData11371)

def cData11373 : TypedTerm cData1375 cData10 :=
  (.pair cData11319 cData11372)

def cData11374 : TypedTerm cData1375 cData11 :=
  (.pair cData1440 cData11373)

def cData11375 : TypedTerm cData1375 cData12 :=
  (.pair cData11289 cData11374)

def cData11376 : TypedTerm cData1375 cData105 :=
  (.pair cData11289 cData11375)

def cData11377 : TypedTerm cData1375 cData7 :=
  (.fst cData11376)

def cData11378 : TypedFormula cData1375 :=
  (.eq cData11377 cData1502)

def cData11379 : TypedTerm cData1375 cData12 :=
  (.snd cData11376)

def cData11380 : TypedTerm cData1375 cData7 :=
  (.fst cData11379)

def cData11381 : TypedFormula cData1375 :=
  (.eq cData11380 cData11377)

def cData11382 : TypedTerm cData1375 cData11 :=
  (.snd cData11379)

def cData11383 : TypedTerm cData1375 cData4 :=
  (.fst cData11382)

def cData11384 : TypedFormula cData1375 :=
  (.eq cData11383 cData1440)

def cData11385 : TypedTerm cData1375 cData10 :=
  (.snd cData11382)

def cData11386 : TypedTerm cData1375 cData5 :=
  (.fst cData11385)

def cData11387 : TypedFormula cData1375 :=
  (.eq cData11386 cData1539)

def cData11388 : List Ty :=
  [cData5, cData5, cData16, cData8, cData5, cData105, cData5, cData12, cData2]

def cData11389 : TypedTerm cData11388 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData11390 : TypedTerm cData11388 cData7 :=
  (.fst cData11389)

def cData11391 : TypedTerm cData11388 cData11 :=
  (.snd cData11389)

def cData11392 : TypedTerm cData11388 cData10 :=
  (.snd cData11391)

def cData11393 : TypedTerm cData11388 cData5 :=
  (.fst cData11392)

def cData11394 : TypedTerm cData11388 cData4 :=
  (.fst cData11393)

def cData11395 : TypedTerm cData11388 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData11396 : TypedTerm cData11388 cData4 :=
  (.fst cData11395)

def cData11397 : TypedTerm cData11388 cData4 :=
  (.star cData11396)

def cData11398 : TypedTerm cData11388 cData4 :=
  (.mul cData11394 cData11397)

def cData11399 : TypedTerm cData11388 cData4 :=
  (.star cData11394)

def cData11400 : TypedTerm cData11388 cData4 :=
  (.mul cData11396 cData11399)

def cData11401 : TypedTerm cData11388 cData4 :=
  (.neg cData11400)

def cData11402 : TypedTerm cData11388 cData4 :=
  (.add cData11398 cData11401)

def cData11403 : TypedTerm cData11388 cData4 :=
  (.snd cData11393)

def cData11404 : TypedTerm cData11388 cData4 :=
  (.snd cData11395)

def cData11405 : TypedTerm cData11388 cData4 :=
  (.star cData11404)

def cData11406 : TypedTerm cData11388 cData4 :=
  (.mul cData11403 cData11405)

def cData11407 : TypedTerm cData11388 cData4 :=
  (.star cData11403)

def cData11408 : TypedTerm cData11388 cData4 :=
  (.mul cData11404 cData11407)

def cData11409 : TypedTerm cData11388 cData4 :=
  (.neg cData11408)

def cData11410 : TypedTerm cData11388 cData4 :=
  (.add cData11406 cData11409)

def cData11411 : TypedTerm cData11388 cData4 :=
  (.add cData11402 cData11410)

def cData11412 : TypedTerm cData11388 cData4 :=
  (.add cData11402 cData11411)

def cData11413 : TypedTerm cData11388 cData5 :=
  (.bound (.succ .zero))

def cData11414 : TypedTerm cData11388 cData4 :=
  (.fst cData11413)

def cData11415 : TypedTerm cData11388 cData4 :=
  (.mul cData11412 cData11414)

def cData11416 : TypedTerm cData11388 cData4 :=
  (.mul cData11394 cData11405)

def cData11417 : TypedTerm cData11388 cData4 :=
  (.mul cData11396 cData11407)

def cData11418 : TypedTerm cData11388 cData4 :=
  (.neg cData11417)

def cData11419 : TypedTerm cData11388 cData4 :=
  (.add cData11416 cData11418)

def cData11420 : TypedTerm cData11388 cData4 :=
  (.snd cData11413)

def cData11421 : TypedTerm cData11388 cData4 :=
  (.mul cData11419 cData11420)

def cData11422 : TypedTerm cData11388 cData4 :=
  (.add cData11415 cData11421)

def cData11423 : TypedTerm cData11388 cData4 :=
  (.mul cData11403 cData11397)

def cData11424 : TypedTerm cData11388 cData4 :=
  (.mul cData11404 cData11399)

def cData11425 : TypedTerm cData11388 cData4 :=
  (.neg cData11424)

def cData11426 : TypedTerm cData11388 cData4 :=
  (.add cData11423 cData11425)

def cData11427 : TypedTerm cData11388 cData4 :=
  (.mul cData11426 cData11414)

def cData11428 : TypedTerm cData11388 cData4 :=
  (.add cData11410 cData11411)

def cData11429 : TypedTerm cData11388 cData4 :=
  (.mul cData11428 cData11420)

def cData11430 : TypedTerm cData11388 cData4 :=
  (.add cData11427 cData11429)

def cData11431 : TypedTerm cData11388 cData5 :=
  (.pair cData11422 cData11430)

def cData11432 : TypedTerm cData11388 cData6 :=
  (.app cData11390 cData11431)

def cData11433 : TypedTerm cData11388 cData5 :=
  (.bound .zero)

def cData11434 : TypedTerm cData11388 cData4 :=
  (.fst cData11433)

def cData11435 : TypedTerm cData11388 cData4 :=
  (.mul cData11412 cData11434)

def cData11436 : TypedTerm cData11388 cData4 :=
  (.snd cData11433)

def cData11437 : TypedTerm cData11388 cData4 :=
  (.mul cData11419 cData11436)

def cData11438 : TypedTerm cData11388 cData4 :=
  (.add cData11435 cData11437)

def cData11439 : TypedTerm cData11388 cData4 :=
  (.mul cData11426 cData11434)

def cData11440 : TypedTerm cData11388 cData4 :=
  (.mul cData11428 cData11436)

def cData11441 : TypedTerm cData11388 cData4 :=
  (.add cData11439 cData11440)

def cData11442 : TypedTerm cData11388 cData5 :=
  (.pair cData11438 cData11441)

def cData11443 : TypedTerm cData11388 cData4 :=
  (.app cData11432 cData11442)

def cData11444 : TypedTerm cData1549 cData6 :=
  (.lam cData11443)

def cData11445 : TypedTerm cData1542 cData7 :=
  (.lam cData11444)

def cData11446 : TypedTerm cData1542 cData4 :=
  (.fst cData1544)

def cData11447 : TypedTerm cData1542 cData5 :=
  (.fst cData1545)

def cData11448 : TypedTerm cData1542 cData4 :=
  (.fst cData11447)

def cData11449 : TypedTerm cData1542 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11450 : TypedTerm cData1542 cData4 :=
  (.fst cData11449)

def cData11451 : TypedTerm cData1542 cData4 :=
  (.star cData11450)

def cData11452 : TypedTerm cData1542 cData4 :=
  (.mul cData11448 cData11451)

def cData11453 : TypedTerm cData1542 cData4 :=
  (.star cData11448)

def cData11454 : TypedTerm cData1542 cData4 :=
  (.mul cData11450 cData11453)

def cData11455 : TypedTerm cData1542 cData4 :=
  (.neg cData11454)

def cData11456 : TypedTerm cData1542 cData4 :=
  (.add cData11452 cData11455)

def cData11457 : TypedTerm cData1542 cData4 :=
  (.snd cData11447)

def cData11458 : TypedTerm cData1542 cData4 :=
  (.snd cData11449)

def cData11459 : TypedTerm cData1542 cData4 :=
  (.star cData11458)

def cData11460 : TypedTerm cData1542 cData4 :=
  (.mul cData11457 cData11459)

def cData11461 : TypedTerm cData1542 cData4 :=
  (.star cData11457)

def cData11462 : TypedTerm cData1542 cData4 :=
  (.mul cData11458 cData11461)

def cData11463 : TypedTerm cData1542 cData4 :=
  (.neg cData11462)

def cData11464 : TypedTerm cData1542 cData4 :=
  (.add cData11460 cData11463)

def cData11465 : TypedTerm cData1542 cData4 :=
  (.add cData11456 cData11464)

def cData11466 : TypedTerm cData1542 cData4 :=
  (.add cData11456 cData11465)

def cData11467 : TypedTerm cData1542 cData4 :=
  (.mul cData11466 cData11448)

def cData11468 : TypedTerm cData1542 cData4 :=
  (.mul cData11448 cData11459)

def cData11469 : TypedTerm cData1542 cData4 :=
  (.mul cData11450 cData11461)

def cData11470 : TypedTerm cData1542 cData4 :=
  (.neg cData11469)

def cData11471 : TypedTerm cData1542 cData4 :=
  (.add cData11468 cData11470)

def cData11472 : TypedTerm cData1542 cData4 :=
  (.mul cData11471 cData11457)

def cData11473 : TypedTerm cData1542 cData4 :=
  (.add cData11467 cData11472)

def cData11474 : TypedTerm cData1542 cData4 :=
  (.mul cData11457 cData11451)

def cData11475 : TypedTerm cData1542 cData4 :=
  (.mul cData11458 cData11453)

def cData11476 : TypedTerm cData1542 cData4 :=
  (.neg cData11475)

def cData11477 : TypedTerm cData1542 cData4 :=
  (.add cData11474 cData11476)

def cData11478 : TypedTerm cData1542 cData4 :=
  (.mul cData11477 cData11448)

def cData11479 : TypedTerm cData1542 cData4 :=
  (.add cData11464 cData11465)

def cData11480 : TypedTerm cData1542 cData4 :=
  (.mul cData11479 cData11457)

def cData11481 : TypedTerm cData1542 cData4 :=
  (.add cData11478 cData11480)

def cData11482 : TypedTerm cData1542 cData5 :=
  (.pair cData11473 cData11481)

def cData11483 : List Ty :=
  [cData8, cData16, cData8, cData5, cData105, cData5, cData12, cData2]

def cData11484 : List Ty :=
  [cData5, cData8, cData16, cData8, cData5, cData105, cData5, cData12, cData2]

def cData11485 : TypedTerm cData11484 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData11486 : TypedTerm cData11484 cData11 :=
  (.snd cData11485)

def cData11487 : TypedTerm cData11484 cData10 :=
  (.snd cData11486)

def cData11488 : TypedTerm cData11484 cData9 :=
  (.snd cData11487)

def cData11489 : TypedTerm cData11484 cData8 :=
  (.bound (.succ .zero))

def cData11490 : TypedTerm cData11484 cData6 :=
  (.app cData11488 cData11489)

def cData11491 : TypedTerm cData11484 cData5 :=
  (.fst cData11487)

def cData11492 : TypedTerm cData11484 cData4 :=
  (.fst cData11491)

def cData11493 : TypedTerm cData11484 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData11494 : TypedTerm cData11484 cData4 :=
  (.fst cData11493)

def cData11495 : TypedTerm cData11484 cData4 :=
  (.star cData11494)

def cData11496 : TypedTerm cData11484 cData4 :=
  (.mul cData11492 cData11495)

def cData11497 : TypedTerm cData11484 cData4 :=
  (.star cData11492)

def cData11498 : TypedTerm cData11484 cData4 :=
  (.mul cData11494 cData11497)

def cData11499 : TypedTerm cData11484 cData4 :=
  (.neg cData11498)

def cData11500 : TypedTerm cData11484 cData4 :=
  (.add cData11496 cData11499)

def cData11501 : TypedTerm cData11484 cData4 :=
  (.snd cData11491)

def cData11502 : TypedTerm cData11484 cData4 :=
  (.snd cData11493)

def cData11503 : TypedTerm cData11484 cData4 :=
  (.star cData11502)

def cData11504 : TypedTerm cData11484 cData4 :=
  (.mul cData11501 cData11503)

def cData11505 : TypedTerm cData11484 cData4 :=
  (.star cData11501)

def cData11506 : TypedTerm cData11484 cData4 :=
  (.mul cData11502 cData11505)

def cData11507 : TypedTerm cData11484 cData4 :=
  (.neg cData11506)

def cData11508 : TypedTerm cData11484 cData4 :=
  (.add cData11504 cData11507)

def cData11509 : TypedTerm cData11484 cData4 :=
  (.add cData11500 cData11508)

def cData11510 : TypedTerm cData11484 cData4 :=
  (.add cData11500 cData11509)

def cData11511 : TypedTerm cData11484 cData4 :=
  (.star cData11510)

def cData11512 : TypedTerm cData11484 cData5 :=
  (.bound .zero)

def cData11513 : TypedTerm cData11484 cData4 :=
  (.fst cData11512)

def cData11514 : TypedTerm cData11484 cData4 :=
  (.mul cData11511 cData11513)

def cData11515 : TypedTerm cData11484 cData4 :=
  (.mul cData11501 cData11495)

def cData11516 : TypedTerm cData11484 cData4 :=
  (.mul cData11502 cData11497)

def cData11517 : TypedTerm cData11484 cData4 :=
  (.neg cData11516)

def cData11518 : TypedTerm cData11484 cData4 :=
  (.add cData11515 cData11517)

def cData11519 : TypedTerm cData11484 cData4 :=
  (.star cData11518)

def cData11520 : TypedTerm cData11484 cData4 :=
  (.snd cData11512)

def cData11521 : TypedTerm cData11484 cData4 :=
  (.mul cData11519 cData11520)

def cData11522 : TypedTerm cData11484 cData4 :=
  (.add cData11514 cData11521)

def cData11523 : TypedTerm cData11484 cData4 :=
  (.mul cData11492 cData11503)

def cData11524 : TypedTerm cData11484 cData4 :=
  (.mul cData11494 cData11505)

def cData11525 : TypedTerm cData11484 cData4 :=
  (.neg cData11524)

def cData11526 : TypedTerm cData11484 cData4 :=
  (.add cData11523 cData11525)

def cData11527 : TypedTerm cData11484 cData4 :=
  (.star cData11526)

def cData11528 : TypedTerm cData11484 cData4 :=
  (.mul cData11527 cData11513)

def cData11529 : TypedTerm cData11484 cData4 :=
  (.add cData11508 cData11509)

def cData11530 : TypedTerm cData11484 cData4 :=
  (.star cData11529)

def cData11531 : TypedTerm cData11484 cData4 :=
  (.mul cData11530 cData11520)

def cData11532 : TypedTerm cData11484 cData4 :=
  (.add cData11528 cData11531)

def cData11533 : TypedTerm cData11484 cData5 :=
  (.pair cData11522 cData11532)

def cData11534 : TypedTerm cData11484 cData4 :=
  (.app cData11490 cData11533)

def cData11535 : TypedTerm cData11483 cData6 :=
  (.lam cData11534)

def cData11536 : TypedTerm cData1542 cData9 :=
  (.lam cData11535)

def cData11537 : TypedTerm cData1542 cData10 :=
  (.pair cData11482 cData11536)

def cData11538 : TypedTerm cData1542 cData11 :=
  (.pair cData11446 cData11537)

def cData11539 : TypedTerm cData1542 cData12 :=
  (.pair cData11445 cData11538)

def cData11540 : TypedTerm cData1542 cData105 :=
  (.pair cData11445 cData11539)

def cData11541 : TypedTerm cData1542 cData12 :=
  (.snd cData11540)

def cData11542 : TypedTerm cData1542 cData11 :=
  (.snd cData11541)

def cData11543 : TypedTerm cData1542 cData10 :=
  (.snd cData11542)

def cData11544 : TypedTerm cData1542 cData9 :=
  (.snd cData11543)

def cData11545 : TypedTerm cData1542 cData6 :=
  (.app cData11544 cData1547)

def cData11546 : TypedFormula cData1542 :=
  (.eq cData11545 cData1643)

def cData11547 : TypedFormula cData1542 :=
  (.imp cData1579 cData11546)

def cData11548 : TypedFormula cData1541 :=
  (.all cData16 cData11547)

def cData11549 : TypedFormula cData1375 :=
  (.all cData8 cData11548)

def cData11550 : TypedFormula cData1375 :=
  (.conj cData11387 cData11549)

def cData11551 : TypedFormula cData1375 :=
  (.conj cData11384 cData11550)

def cData11552 : TypedFormula cData1375 :=
  (.conj cData11381 cData11551)

def cData11553 : TypedFormula cData1375 :=
  (.conj cData11378 cData11552)

def cData11554 : TypedFormula cData1375 :=
  (.conj cData1442 cData11553)

def cData11555 : TypedFormula cData1330 :=
  (.ex cData5 cData11554)

def cData11556 : TypedFormula cData1330 :=
  (.conj cData1419 cData11555)

def cData11557 : TypedFormula cData1330 :=
  (.conj cData11247 cData11556)

def cData11558 : TypedFormula cData1330 :=
  (.imp cData11557 cData2779)

def cData11559 : TypedFormula cData1330 :=
  (.imp cData1655 cData11558)

def cData11560 : TypedFormula cData1330 :=
  (.imp cData11074 cData11559)

def cData11561 : TypedFormula cData1330 :=
  (.imp cData11083 cData11560)

def cData11562 : TypedTerm cData1658 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData11563 : TypedTerm cData1658 cData11 :=
  (.snd cData11562)

def cData11564 : TypedTerm cData1658 cData10 :=
  (.snd cData11563)

def cData11565 : TypedTerm cData1658 cData9 :=
  (.snd cData11564)

def cData11566 : TypedTerm cData1658 cData6 :=
  (.app cData11565 cData1664)

def cData11567 : TypedFormula cData1658 :=
  (.eq cData11566 cData1695)

def cData11568 : TypedFormula cData1657 :=
  (.ex cData16 cData11567)

def cData11569 : TypedFormula cData1656 :=
  (.all cData8 cData11568)

def cData11570 : TypedTerm cData1701 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData11571 : TypedFormula cData1701 :=
  (.eq cData1752 cData11570)

def cData11572 : TypedFormula cData1701 :=
  (.imp cData1768 cData11571)

def cData11573 : TypedFormula cData1656 :=
  (.all cData5 cData11572)

def cData11574 : TypedTerm cData1658 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData11575 : TypedTerm cData1658 cData12 :=
  (.snd cData11574)

def cData11576 : TypedTerm cData1658 cData11 :=
  (.snd cData11575)

def cData11577 : TypedTerm cData1658 cData10 :=
  (.snd cData11576)

def cData11578 : TypedTerm cData1658 cData9 :=
  (.snd cData11577)

def cData11579 : TypedTerm cData1658 cData6 :=
  (.app cData11578 cData1664)

def cData11580 : TypedFormula cData1658 :=
  (.eq cData11579 cData1695)

def cData11581 : TypedFormula cData1657 :=
  (.ex cData16 cData11580)

def cData11582 : TypedFormula cData1656 :=
  (.all cData8 cData11581)

def cData11583 : TypedTerm cData1701 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData11584 : TypedTerm cData1701 cData7 :=
  (.fst cData11583)

def cData11585 : TypedFormula cData1701 :=
  (.eq cData11584 cData1828)

def cData11586 : TypedTerm cData1701 cData12 :=
  (.snd cData11583)

def cData11587 : TypedTerm cData1701 cData7 :=
  (.fst cData11586)

def cData11588 : TypedFormula cData1701 :=
  (.eq cData11587 cData11584)

def cData11589 : TypedTerm cData1701 cData11 :=
  (.snd cData11586)

def cData11590 : TypedTerm cData1701 cData4 :=
  (.fst cData11589)

def cData11591 : TypedFormula cData1701 :=
  (.eq cData11590 cData1766)

def cData11592 : TypedTerm cData1701 cData10 :=
  (.snd cData11589)

def cData11593 : TypedTerm cData1701 cData5 :=
  (.fst cData11592)

def cData11594 : TypedFormula cData1701 :=
  (.eq cData11593 cData1865)

def cData11595 : TypedTerm cData1868 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11596 : TypedTerm cData1868 cData12 :=
  (.snd cData11595)

def cData11597 : TypedTerm cData1868 cData11 :=
  (.snd cData11596)

def cData11598 : TypedTerm cData1868 cData10 :=
  (.snd cData11597)

def cData11599 : TypedTerm cData1868 cData9 :=
  (.snd cData11598)

def cData11600 : TypedTerm cData1868 cData6 :=
  (.app cData11599 cData1873)

def cData11601 : TypedFormula cData1868 :=
  (.eq cData11600 cData1969)

def cData11602 : TypedFormula cData1868 :=
  (.imp cData1905 cData11601)

def cData11603 : TypedFormula cData1867 :=
  (.all cData16 cData11602)

def cData11604 : TypedFormula cData1701 :=
  (.all cData8 cData11603)

def cData11605 : TypedFormula cData1701 :=
  (.conj cData11594 cData11604)

def cData11606 : TypedFormula cData1701 :=
  (.conj cData11591 cData11605)

def cData11607 : TypedFormula cData1701 :=
  (.conj cData11588 cData11606)

def cData11608 : TypedFormula cData1701 :=
  (.conj cData11585 cData11607)

def cData11609 : TypedFormula cData1701 :=
  (.conj cData1768 cData11608)

def cData11610 : TypedFormula cData1656 :=
  (.ex cData5 cData11609)

def cData11611 : TypedFormula cData1656 :=
  (.conj cData1745 cData11610)

def cData11612 : TypedFormula cData1656 :=
  (.conj cData11582 cData11611)

def cData11613 : TypedFormula cData1656 :=
  (.eq cData1983 cData1982)

def cData11614 : TypedFormula cData1656 :=
  (.imp cData1981 cData11613)

def cData11615 : TypedFormula cData1656 :=
  (.imp cData11612 cData11614)

def cData11616 : TypedFormula cData1656 :=
  (.imp cData11573 cData11615)

def cData11617 : TypedFormula cData1656 :=
  (.imp cData11569 cData11616)

def cData11618 : TypedFormula cData1330 :=
  (.all cData105 cData11617)

def cData11619 : List Ty :=
  [cData105, cData105, cData105, cData5, cData12, cData2]

def cData11620 : List Ty :=
  [cData8, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11621 : List Ty :=
  [cData16, cData8, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11622 : TypedTerm cData11621 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData11623 : TypedTerm cData11621 cData11 :=
  (.snd cData11622)

def cData11624 : TypedTerm cData11621 cData10 :=
  (.snd cData11623)

def cData11625 : TypedTerm cData11621 cData9 :=
  (.snd cData11624)

def cData11626 : TypedTerm cData11621 cData8 :=
  (.bound (.succ .zero))

def cData11627 : TypedTerm cData11621 cData6 :=
  (.app cData11625 cData11626)

def cData11628 : List Ty :=
  [cData5, cData16, cData8, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11629 : TypedTerm cData11628 cData16 :=
  (.bound (.succ .zero))

def cData11630 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11631 : TypedTerm cData11630 cData15 :=
  (.bound .zero)

def cData11632 : TypedTerm cData11630 cData4 :=
  (.fst cData11631)

def cData11633 : TypedTerm cData11630 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData11634 : TypedTerm cData11630 cData4 :=
  .one

def cData11635 : TypedTerm cData11630 cData5 :=
  (.bound (.succ .zero))

def cData11636 : TypedTerm cData11630 cData4 :=
  (.fst cData11635)

def cData11637 : TypedTerm cData11630 cData5 :=
  (.snd cData11631)

def cData11638 : TypedTerm cData11630 cData4 :=
  (.fst cData11637)

def cData11639 : TypedTerm cData11630 cData4 :=
  (.star cData11638)

def cData11640 : TypedTerm cData11630 cData4 :=
  (.mul cData11636 cData11639)

def cData11641 : TypedTerm cData11630 cData4 :=
  (.snd cData11635)

def cData11642 : TypedTerm cData11630 cData4 :=
  (.snd cData11637)

def cData11643 : TypedTerm cData11630 cData4 :=
  (.star cData11642)

def cData11644 : TypedTerm cData11630 cData4 :=
  (.mul cData11641 cData11643)

def cData11645 : TypedTerm cData11630 cData4 :=
  (.add cData11640 cData11644)

def cData11646 : TypedTerm cData11630 cData4 :=
  (.add cData11634 cData11645)

def cData11647 : TypedTerm cData11630 cData4 :=
  (.mul cData11646 cData11646)

def cData11648 : TypedTerm cData11630 cData4 :=
  (.mul cData11647 cData11646)

def cData11649 : TypedTerm cData11630 cData4 :=
  (.neg cData11645)

def cData11650 : TypedTerm cData11630 cData4 :=
  (.add cData11634 cData11649)

def cData11651 : TypedTerm cData11630 cData4 :=
  (.mul cData11650 cData11650)

def cData11652 : TypedTerm cData11630 cData4 :=
  (.mul cData11651 cData11650)

def cData11653 : TypedTerm cData11630 cData4 :=
  (.inv cData11652)

def cData11654 : TypedTerm cData11630 cData4 :=
  (.ite cData11633 cData11648 cData11653)

def cData11655 : TypedTerm cData11630 cData4 :=
  (.mul cData11632 cData11654)

def cData11656 : TypedTerm cData11628 cData4 :=
  (.sum cData11629 cData11655)

def cData11657 : TypedTerm cData11621 cData6 :=
  (.lam cData11656)

def cData11658 : TypedFormula cData11621 :=
  (.eq cData11627 cData11657)

def cData11659 : TypedFormula cData11620 :=
  (.ex cData16 cData11658)

def cData11660 : TypedFormula cData11619 :=
  (.all cData8 cData11659)

def cData11661 : List Ty :=
  [cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11662 : TypedTerm cData11661 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData11663 : TypedTerm cData11661 cData11 :=
  (.snd cData11662)

def cData11664 : TypedTerm cData11661 cData10 :=
  (.snd cData11663)

def cData11665 : TypedTerm cData11661 cData5 :=
  (.fst cData11664)

def cData11666 : TypedTerm cData11661 cData4 :=
  (.fst cData11665)

def cData11667 : TypedTerm cData11661 cData4 :=
  (.star cData11666)

def cData11668 : TypedTerm cData11661 cData5 :=
  (.bound .zero)

def cData11669 : TypedTerm cData11661 cData4 :=
  (.fst cData11668)

def cData11670 : TypedTerm cData11661 cData4 :=
  (.mul cData11667 cData11669)

def cData11671 : TypedTerm cData11661 cData4 :=
  (.snd cData11665)

def cData11672 : TypedTerm cData11661 cData4 :=
  (.star cData11671)

def cData11673 : TypedTerm cData11661 cData4 :=
  (.snd cData11668)

def cData11674 : TypedTerm cData11661 cData4 :=
  (.mul cData11672 cData11673)

def cData11675 : TypedTerm cData11661 cData4 :=
  (.add cData11670 cData11674)

def cData11676 : TypedTerm cData11661 cData4 :=
  .zero

def cData11677 : TypedFormula cData11661 :=
  (.eq cData11675 cData11676)

def cData11678 : TypedTerm cData11661 cData4 :=
  (.mul cData11666 cData11673)

def cData11679 : TypedTerm cData11661 cData4 :=
  (.mul cData11671 cData11669)

def cData11680 : TypedTerm cData11661 cData4 :=
  (.neg cData11679)

def cData11681 : TypedTerm cData11661 cData4 :=
  (.add cData11678 cData11680)

def cData11682 : TypedTerm cData11661 cData4 :=
  (.fst cData11663)

def cData11683 : TypedFormula cData11661 :=
  (.eq cData11681 cData11682)

def cData11684 : TypedFormula cData11661 :=
  (.conj cData11677 cData11683)

def cData11685 : TypedTerm cData11661 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11686 : TypedFormula cData11661 :=
  (.eq cData11668 cData11685)

def cData11687 : TypedFormula cData11661 :=
  (.imp cData11684 cData11686)

def cData11688 : TypedFormula cData11619 :=
  (.all cData5 cData11687)

def cData11689 : TypedTerm cData11621 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData11690 : TypedTerm cData11621 cData12 :=
  (.snd cData11689)

def cData11691 : TypedTerm cData11621 cData11 :=
  (.snd cData11690)

def cData11692 : TypedTerm cData11621 cData10 :=
  (.snd cData11691)

def cData11693 : TypedTerm cData11621 cData9 :=
  (.snd cData11692)

def cData11694 : TypedTerm cData11621 cData6 :=
  (.app cData11693 cData11626)

def cData11695 : TypedFormula cData11621 :=
  (.eq cData11694 cData11657)

def cData11696 : TypedFormula cData11620 :=
  (.ex cData16 cData11695)

def cData11697 : TypedFormula cData11619 :=
  (.all cData8 cData11696)

def cData11698 : TypedTerm cData11619 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11699 : TypedTerm cData11619 cData7 :=
  (.fst cData11698)

def cData11700 : List Ty :=
  [cData5, cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11701 : TypedTerm cData11700 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData11702 : TypedTerm cData11700 cData4 :=
  .one

def cData11703 : TypedTerm cData11700 cData5 :=
  (.bound (.succ .zero))

def cData11704 : TypedTerm cData11700 cData4 :=
  (.fst cData11703)

def cData11705 : TypedTerm cData11700 cData5 :=
  (.bound .zero)

def cData11706 : TypedTerm cData11700 cData4 :=
  (.fst cData11705)

def cData11707 : TypedTerm cData11700 cData4 :=
  (.star cData11706)

def cData11708 : TypedTerm cData11700 cData4 :=
  (.mul cData11704 cData11707)

def cData11709 : TypedTerm cData11700 cData4 :=
  (.snd cData11703)

def cData11710 : TypedTerm cData11700 cData4 :=
  (.snd cData11705)

def cData11711 : TypedTerm cData11700 cData4 :=
  (.star cData11710)

def cData11712 : TypedTerm cData11700 cData4 :=
  (.mul cData11709 cData11711)

def cData11713 : TypedTerm cData11700 cData4 :=
  (.add cData11708 cData11712)

def cData11714 : TypedTerm cData11700 cData4 :=
  (.add cData11702 cData11713)

def cData11715 : TypedTerm cData11700 cData4 :=
  (.mul cData11714 cData11714)

def cData11716 : TypedTerm cData11700 cData4 :=
  (.mul cData11715 cData11714)

def cData11717 : TypedTerm cData11700 cData4 :=
  (.neg cData11713)

def cData11718 : TypedTerm cData11700 cData4 :=
  (.add cData11702 cData11717)

def cData11719 : TypedTerm cData11700 cData4 :=
  (.mul cData11718 cData11718)

def cData11720 : TypedTerm cData11700 cData4 :=
  (.mul cData11719 cData11718)

def cData11721 : TypedTerm cData11700 cData4 :=
  (.inv cData11720)

def cData11722 : TypedTerm cData11700 cData4 :=
  (.ite cData11701 cData11716 cData11721)

def cData11723 : TypedTerm cData11661 cData6 :=
  (.lam cData11722)

def cData11724 : TypedTerm cData11619 cData7 :=
  (.lam cData11723)

def cData11725 : TypedFormula cData11619 :=
  (.eq cData11699 cData11724)

def cData11726 : TypedTerm cData11619 cData11 :=
  (.snd cData11698)

def cData11727 : TypedTerm cData11619 cData4 :=
  (.fst cData11726)

def cData11728 : TypedTerm cData11619 cData4 :=
  (.star cData11727)

def cData11729 : TypedTerm cData11619 cData4 :=
  (.mul cData11728 cData11727)

def cData11730 : TypedTerm cData11619 cData4 :=
  .one

def cData11731 : TypedFormula cData11619 :=
  (.eq cData11729 cData11730)

def cData11732 : TypedTerm cData11619 cData10 :=
  (.snd cData11726)

def cData11733 : TypedTerm cData11619 cData5 :=
  (.fst cData11732)

def cData11734 : TypedTerm cData11619 cData4 :=
  (.fst cData11733)

def cData11735 : TypedTerm cData11619 cData4 :=
  (.star cData11734)

def cData11736 : TypedTerm cData11619 cData4 :=
  (.mul cData11735 cData11734)

def cData11737 : TypedTerm cData11619 cData4 :=
  (.snd cData11733)

def cData11738 : TypedTerm cData11619 cData4 :=
  (.star cData11737)

def cData11739 : TypedTerm cData11619 cData4 :=
  (.mul cData11738 cData11737)

def cData11740 : TypedTerm cData11619 cData4 :=
  (.add cData11736 cData11739)

def cData11741 : TypedFormula cData11619 :=
  (.eq cData11740 cData11730)

def cData11742 : TypedFormula cData11619 :=
  (.conj cData11731 cData11741)

def cData11743 : TypedFormula cData11619 :=
  (.conj cData11725 cData11742)

def cData11744 : TypedTerm cData11661 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData11745 : TypedTerm cData11661 cData7 :=
  (.fst cData11744)

def cData11746 : List Ty :=
  [cData5, cData5, cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11747 : TypedTerm cData11746 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData11748 : TypedTerm cData11746 cData7 :=
  (.fst cData11747)

def cData11749 : TypedTerm cData11746 cData11 :=
  (.snd cData11747)

def cData11750 : TypedTerm cData11746 cData10 :=
  (.snd cData11749)

def cData11751 : TypedTerm cData11746 cData5 :=
  (.fst cData11750)

def cData11752 : TypedTerm cData11746 cData4 :=
  (.fst cData11751)

def cData11753 : TypedTerm cData11746 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData11754 : TypedTerm cData11746 cData4 :=
  (.fst cData11753)

def cData11755 : TypedTerm cData11746 cData4 :=
  (.star cData11754)

def cData11756 : TypedTerm cData11746 cData4 :=
  (.mul cData11752 cData11755)

def cData11757 : TypedTerm cData11746 cData4 :=
  (.star cData11752)

def cData11758 : TypedTerm cData11746 cData4 :=
  (.mul cData11754 cData11757)

def cData11759 : TypedTerm cData11746 cData4 :=
  (.neg cData11758)

def cData11760 : TypedTerm cData11746 cData4 :=
  (.add cData11756 cData11759)

def cData11761 : TypedTerm cData11746 cData4 :=
  (.snd cData11751)

def cData11762 : TypedTerm cData11746 cData4 :=
  (.snd cData11753)

def cData11763 : TypedTerm cData11746 cData4 :=
  (.star cData11762)

def cData11764 : TypedTerm cData11746 cData4 :=
  (.mul cData11761 cData11763)

def cData11765 : TypedTerm cData11746 cData4 :=
  (.star cData11761)

def cData11766 : TypedTerm cData11746 cData4 :=
  (.mul cData11762 cData11765)

def cData11767 : TypedTerm cData11746 cData4 :=
  (.neg cData11766)

def cData11768 : TypedTerm cData11746 cData4 :=
  (.add cData11764 cData11767)

def cData11769 : TypedTerm cData11746 cData4 :=
  (.add cData11760 cData11768)

def cData11770 : TypedTerm cData11746 cData4 :=
  (.add cData11760 cData11769)

def cData11771 : TypedTerm cData11746 cData5 :=
  (.bound (.succ .zero))

def cData11772 : TypedTerm cData11746 cData4 :=
  (.fst cData11771)

def cData11773 : TypedTerm cData11746 cData4 :=
  (.mul cData11770 cData11772)

def cData11774 : TypedTerm cData11746 cData4 :=
  (.mul cData11752 cData11763)

def cData11775 : TypedTerm cData11746 cData4 :=
  (.mul cData11754 cData11765)

def cData11776 : TypedTerm cData11746 cData4 :=
  (.neg cData11775)

def cData11777 : TypedTerm cData11746 cData4 :=
  (.add cData11774 cData11776)

def cData11778 : TypedTerm cData11746 cData4 :=
  (.snd cData11771)

def cData11779 : TypedTerm cData11746 cData4 :=
  (.mul cData11777 cData11778)

def cData11780 : TypedTerm cData11746 cData4 :=
  (.add cData11773 cData11779)

def cData11781 : TypedTerm cData11746 cData4 :=
  (.mul cData11761 cData11755)

def cData11782 : TypedTerm cData11746 cData4 :=
  (.mul cData11762 cData11757)

def cData11783 : TypedTerm cData11746 cData4 :=
  (.neg cData11782)

def cData11784 : TypedTerm cData11746 cData4 :=
  (.add cData11781 cData11783)

def cData11785 : TypedTerm cData11746 cData4 :=
  (.mul cData11784 cData11772)

def cData11786 : TypedTerm cData11746 cData4 :=
  (.add cData11768 cData11769)

def cData11787 : TypedTerm cData11746 cData4 :=
  (.mul cData11786 cData11778)

def cData11788 : TypedTerm cData11746 cData4 :=
  (.add cData11785 cData11787)

def cData11789 : TypedTerm cData11746 cData5 :=
  (.pair cData11780 cData11788)

def cData11790 : TypedTerm cData11746 cData6 :=
  (.app cData11748 cData11789)

def cData11791 : TypedTerm cData11746 cData5 :=
  (.bound .zero)

def cData11792 : TypedTerm cData11746 cData4 :=
  (.fst cData11791)

def cData11793 : TypedTerm cData11746 cData4 :=
  (.mul cData11770 cData11792)

def cData11794 : TypedTerm cData11746 cData4 :=
  (.snd cData11791)

def cData11795 : TypedTerm cData11746 cData4 :=
  (.mul cData11777 cData11794)

def cData11796 : TypedTerm cData11746 cData4 :=
  (.add cData11793 cData11795)

def cData11797 : TypedTerm cData11746 cData4 :=
  (.mul cData11784 cData11792)

def cData11798 : TypedTerm cData11746 cData4 :=
  (.mul cData11786 cData11794)

def cData11799 : TypedTerm cData11746 cData4 :=
  (.add cData11797 cData11798)

def cData11800 : TypedTerm cData11746 cData5 :=
  (.pair cData11796 cData11799)

def cData11801 : TypedTerm cData11746 cData4 :=
  (.app cData11790 cData11800)

def cData11802 : TypedTerm cData11700 cData6 :=
  (.lam cData11801)

def cData11803 : TypedTerm cData11661 cData7 :=
  (.lam cData11802)

def cData11804 : TypedFormula cData11661 :=
  (.eq cData11745 cData11803)

def cData11805 : TypedTerm cData11661 cData12 :=
  (.snd cData11744)

def cData11806 : TypedTerm cData11661 cData7 :=
  (.fst cData11805)

def cData11807 : TypedFormula cData11661 :=
  (.eq cData11806 cData11745)

def cData11808 : TypedTerm cData11661 cData11 :=
  (.snd cData11805)

def cData11809 : TypedTerm cData11661 cData4 :=
  (.fst cData11808)

def cData11810 : TypedFormula cData11661 :=
  (.eq cData11809 cData11682)

def cData11811 : TypedTerm cData11661 cData10 :=
  (.snd cData11808)

def cData11812 : TypedTerm cData11661 cData5 :=
  (.fst cData11811)

def cData11813 : TypedTerm cData11661 cData4 :=
  (.star cData11669)

def cData11814 : TypedTerm cData11661 cData4 :=
  (.mul cData11666 cData11813)

def cData11815 : TypedTerm cData11661 cData4 :=
  (.mul cData11669 cData11667)

def cData11816 : TypedTerm cData11661 cData4 :=
  (.neg cData11815)

def cData11817 : TypedTerm cData11661 cData4 :=
  (.add cData11814 cData11816)

def cData11818 : TypedTerm cData11661 cData4 :=
  (.star cData11673)

def cData11819 : TypedTerm cData11661 cData4 :=
  (.mul cData11671 cData11818)

def cData11820 : TypedTerm cData11661 cData4 :=
  (.mul cData11673 cData11672)

def cData11821 : TypedTerm cData11661 cData4 :=
  (.neg cData11820)

def cData11822 : TypedTerm cData11661 cData4 :=
  (.add cData11819 cData11821)

def cData11823 : TypedTerm cData11661 cData4 :=
  (.add cData11817 cData11822)

def cData11824 : TypedTerm cData11661 cData4 :=
  (.add cData11817 cData11823)

def cData11825 : TypedTerm cData11661 cData4 :=
  (.mul cData11824 cData11666)

def cData11826 : TypedTerm cData11661 cData4 :=
  (.mul cData11666 cData11818)

def cData11827 : TypedTerm cData11661 cData4 :=
  (.mul cData11669 cData11672)

def cData11828 : TypedTerm cData11661 cData4 :=
  (.neg cData11827)

def cData11829 : TypedTerm cData11661 cData4 :=
  (.add cData11826 cData11828)

def cData11830 : TypedTerm cData11661 cData4 :=
  (.mul cData11829 cData11671)

def cData11831 : TypedTerm cData11661 cData4 :=
  (.add cData11825 cData11830)

def cData11832 : TypedTerm cData11661 cData4 :=
  (.mul cData11671 cData11813)

def cData11833 : TypedTerm cData11661 cData4 :=
  (.mul cData11673 cData11667)

def cData11834 : TypedTerm cData11661 cData4 :=
  (.neg cData11833)

def cData11835 : TypedTerm cData11661 cData4 :=
  (.add cData11832 cData11834)

def cData11836 : TypedTerm cData11661 cData4 :=
  (.mul cData11835 cData11666)

def cData11837 : TypedTerm cData11661 cData4 :=
  (.add cData11822 cData11823)

def cData11838 : TypedTerm cData11661 cData4 :=
  (.mul cData11837 cData11671)

def cData11839 : TypedTerm cData11661 cData4 :=
  (.add cData11836 cData11838)

def cData11840 : TypedTerm cData11661 cData5 :=
  (.pair cData11831 cData11839)

def cData11841 : TypedFormula cData11661 :=
  (.eq cData11812 cData11840)

def cData11842 : List Ty :=
  [cData8, cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11843 : List Ty :=
  [cData16, cData8, cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11844 : TypedTerm cData11843 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData11845 : TypedTerm cData11843 cData11 :=
  (.snd cData11844)

def cData11846 : TypedTerm cData11843 cData10 :=
  (.snd cData11845)

def cData11847 : TypedTerm cData11843 cData9 :=
  (.snd cData11846)

def cData11848 : TypedTerm cData11843 cData8 :=
  (.bound (.succ .zero))

def cData11849 : TypedTerm cData11843 cData6 :=
  (.app cData11847 cData11848)

def cData11850 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11851 : TypedTerm cData11850 cData16 :=
  (.bound (.succ .zero))

def cData11852 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData105, cData105, cData5, cData12, cData2]

def cData11853 : TypedTerm cData11852 cData15 :=
  (.bound .zero)

def cData11854 : TypedTerm cData11852 cData4 :=
  (.fst cData11853)

def cData11855 : TypedTerm cData11852 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData11856 : TypedTerm cData11852 cData4 :=
  .one

def cData11857 : TypedTerm cData11852 cData5 :=
  (.bound (.succ .zero))

def cData11858 : TypedTerm cData11852 cData4 :=
  (.fst cData11857)

def cData11859 : TypedTerm cData11852 cData5 :=
  (.snd cData11853)

def cData11860 : TypedTerm cData11852 cData4 :=
  (.fst cData11859)

def cData11861 : TypedTerm cData11852 cData4 :=
  (.star cData11860)

def cData11862 : TypedTerm cData11852 cData4 :=
  (.mul cData11858 cData11861)

def cData11863 : TypedTerm cData11852 cData4 :=
  (.snd cData11857)

def cData11864 : TypedTerm cData11852 cData4 :=
  (.snd cData11859)

def cData11865 : TypedTerm cData11852 cData4 :=
  (.star cData11864)

def cData11866 : TypedTerm cData11852 cData4 :=
  (.mul cData11863 cData11865)

def cData11867 : TypedTerm cData11852 cData4 :=
  (.add cData11862 cData11866)

def cData11868 : TypedTerm cData11852 cData4 :=
  (.add cData11856 cData11867)

def cData11869 : TypedTerm cData11852 cData4 :=
  (.mul cData11868 cData11868)

def cData11870 : TypedTerm cData11852 cData4 :=
  (.mul cData11869 cData11868)

def cData11871 : TypedTerm cData11852 cData4 :=
  (.neg cData11867)

def cData11872 : TypedTerm cData11852 cData4 :=
  (.add cData11856 cData11871)

def cData11873 : TypedTerm cData11852 cData4 :=
  (.mul cData11872 cData11872)

def cData11874 : TypedTerm cData11852 cData4 :=
  (.mul cData11873 cData11872)

def cData11875 : TypedTerm cData11852 cData4 :=
  (.inv cData11874)

def cData11876 : TypedTerm cData11852 cData4 :=
  (.ite cData11855 cData11870 cData11875)

def cData11877 : TypedTerm cData11852 cData4 :=
  (.mul cData11854 cData11876)

def cData11878 : TypedTerm cData11850 cData4 :=
  (.sum cData11851 cData11877)

def cData11879 : TypedTerm cData11843 cData6 :=
  (.lam cData11878)

def cData11880 : TypedFormula cData11843 :=
  (.eq cData11849 cData11879)

def cData11881 : TypedTerm cData11843 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11882 : TypedTerm cData11843 cData12 :=
  (.snd cData11881)

def cData11883 : TypedTerm cData11843 cData11 :=
  (.snd cData11882)

def cData11884 : TypedTerm cData11843 cData10 :=
  (.snd cData11883)

def cData11885 : TypedTerm cData11843 cData9 :=
  (.snd cData11884)

def cData11886 : TypedTerm cData11843 cData6 :=
  (.app cData11885 cData11848)

def cData11887 : TypedTerm cData11852 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData11888 : TypedTerm cData11852 cData11 :=
  (.snd cData11887)

def cData11889 : TypedTerm cData11852 cData10 :=
  (.snd cData11888)

def cData11890 : TypedTerm cData11852 cData5 :=
  (.fst cData11889)

def cData11891 : TypedTerm cData11852 cData4 :=
  (.fst cData11890)

def cData11892 : TypedTerm cData11852 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData11893 : TypedTerm cData11852 cData4 :=
  (.fst cData11892)

def cData11894 : TypedTerm cData11852 cData4 :=
  (.star cData11893)

def cData11895 : TypedTerm cData11852 cData4 :=
  (.mul cData11891 cData11894)

def cData11896 : TypedTerm cData11852 cData4 :=
  (.star cData11891)

def cData11897 : TypedTerm cData11852 cData4 :=
  (.mul cData11893 cData11896)

def cData11898 : TypedTerm cData11852 cData4 :=
  (.neg cData11897)

def cData11899 : TypedTerm cData11852 cData4 :=
  (.add cData11895 cData11898)

def cData11900 : TypedTerm cData11852 cData4 :=
  (.snd cData11890)

def cData11901 : TypedTerm cData11852 cData4 :=
  (.snd cData11892)

def cData11902 : TypedTerm cData11852 cData4 :=
  (.star cData11901)

def cData11903 : TypedTerm cData11852 cData4 :=
  (.mul cData11900 cData11902)

def cData11904 : TypedTerm cData11852 cData4 :=
  (.star cData11900)

def cData11905 : TypedTerm cData11852 cData4 :=
  (.mul cData11901 cData11904)

def cData11906 : TypedTerm cData11852 cData4 :=
  (.neg cData11905)

def cData11907 : TypedTerm cData11852 cData4 :=
  (.add cData11903 cData11906)

def cData11908 : TypedTerm cData11852 cData4 :=
  (.add cData11899 cData11907)

def cData11909 : TypedTerm cData11852 cData4 :=
  (.add cData11899 cData11908)

def cData11910 : TypedTerm cData11852 cData4 :=
  (.mul cData11909 cData11860)

def cData11911 : TypedTerm cData11852 cData4 :=
  (.mul cData11891 cData11902)

def cData11912 : TypedTerm cData11852 cData4 :=
  (.mul cData11893 cData11904)

def cData11913 : TypedTerm cData11852 cData4 :=
  (.neg cData11912)

def cData11914 : TypedTerm cData11852 cData4 :=
  (.add cData11911 cData11913)

def cData11915 : TypedTerm cData11852 cData4 :=
  (.mul cData11914 cData11864)

def cData11916 : TypedTerm cData11852 cData4 :=
  (.add cData11910 cData11915)

def cData11917 : TypedTerm cData11852 cData4 :=
  (.mul cData11900 cData11894)

def cData11918 : TypedTerm cData11852 cData4 :=
  (.mul cData11901 cData11896)

def cData11919 : TypedTerm cData11852 cData4 :=
  (.neg cData11918)

def cData11920 : TypedTerm cData11852 cData4 :=
  (.add cData11917 cData11919)

def cData11921 : TypedTerm cData11852 cData4 :=
  (.mul cData11920 cData11860)

def cData11922 : TypedTerm cData11852 cData4 :=
  (.add cData11907 cData11908)

def cData11923 : TypedTerm cData11852 cData4 :=
  (.mul cData11922 cData11864)

def cData11924 : TypedTerm cData11852 cData4 :=
  (.add cData11921 cData11923)

def cData11925 : TypedTerm cData11852 cData5 :=
  (.pair cData11916 cData11924)

def cData11926 : TypedTerm cData11852 cData4 :=
  (.fst cData11925)

def cData11927 : TypedTerm cData11852 cData4 :=
  (.star cData11926)

def cData11928 : TypedTerm cData11852 cData4 :=
  (.mul cData11858 cData11927)

def cData11929 : TypedTerm cData11852 cData4 :=
  (.snd cData11925)

def cData11930 : TypedTerm cData11852 cData4 :=
  (.star cData11929)

def cData11931 : TypedTerm cData11852 cData4 :=
  (.mul cData11863 cData11930)

def cData11932 : TypedTerm cData11852 cData4 :=
  (.add cData11928 cData11931)

def cData11933 : TypedTerm cData11852 cData4 :=
  (.add cData11856 cData11932)

def cData11934 : TypedTerm cData11852 cData4 :=
  (.mul cData11933 cData11933)

def cData11935 : TypedTerm cData11852 cData4 :=
  (.mul cData11934 cData11933)

def cData11936 : TypedTerm cData11852 cData4 :=
  (.neg cData11932)

def cData11937 : TypedTerm cData11852 cData4 :=
  (.add cData11856 cData11936)

def cData11938 : TypedTerm cData11852 cData4 :=
  (.mul cData11937 cData11937)

def cData11939 : TypedTerm cData11852 cData4 :=
  (.mul cData11938 cData11937)

def cData11940 : TypedTerm cData11852 cData4 :=
  (.inv cData11939)

def cData11941 : TypedTerm cData11852 cData4 :=
  (.ite cData11855 cData11935 cData11940)

def cData11942 : TypedTerm cData11852 cData4 :=
  (.mul cData11854 cData11941)

def cData11943 : TypedTerm cData11850 cData4 :=
  (.sum cData11851 cData11942)

def cData11944 : TypedTerm cData11843 cData6 :=
  (.lam cData11943)

def cData11945 : TypedFormula cData11843 :=
  (.eq cData11886 cData11944)

def cData11946 : TypedFormula cData11843 :=
  (.imp cData11880 cData11945)

def cData11947 : TypedFormula cData11842 :=
  (.all cData16 cData11946)

def cData11948 : TypedFormula cData11661 :=
  (.all cData8 cData11947)

def cData11949 : TypedFormula cData11661 :=
  (.conj cData11841 cData11948)

def cData11950 : TypedFormula cData11661 :=
  (.conj cData11810 cData11949)

def cData11951 : TypedFormula cData11661 :=
  (.conj cData11807 cData11950)

def cData11952 : TypedFormula cData11661 :=
  (.conj cData11804 cData11951)

def cData11953 : TypedFormula cData11661 :=
  (.conj cData11684 cData11952)

def cData11954 : TypedFormula cData11619 :=
  (.ex cData5 cData11953)

def cData11955 : TypedFormula cData11619 :=
  (.conj cData11743 cData11954)

def cData11956 : TypedFormula cData11619 :=
  (.conj cData11697 cData11955)

def cData11957 : TypedTerm cData11621 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData11958 : TypedTerm cData11621 cData12 :=
  (.snd cData11957)

def cData11959 : TypedTerm cData11621 cData11 :=
  (.snd cData11958)

def cData11960 : TypedTerm cData11621 cData10 :=
  (.snd cData11959)

def cData11961 : TypedTerm cData11621 cData9 :=
  (.snd cData11960)

def cData11962 : TypedTerm cData11621 cData6 :=
  (.app cData11961 cData11626)

def cData11963 : TypedFormula cData11621 :=
  (.eq cData11962 cData11657)

def cData11964 : TypedFormula cData11620 :=
  (.ex cData16 cData11963)

def cData11965 : TypedFormula cData11619 :=
  (.all cData8 cData11964)

def cData11966 : TypedTerm cData11661 cData105 :=
  (.bound (.succ .zero))

def cData11967 : TypedTerm cData11661 cData7 :=
  (.fst cData11966)

def cData11968 : TypedFormula cData11661 :=
  (.eq cData11967 cData11803)

def cData11969 : TypedTerm cData11661 cData12 :=
  (.snd cData11966)

def cData11970 : TypedTerm cData11661 cData7 :=
  (.fst cData11969)

def cData11971 : TypedFormula cData11661 :=
  (.eq cData11970 cData11967)

def cData11972 : TypedTerm cData11661 cData11 :=
  (.snd cData11969)

def cData11973 : TypedTerm cData11661 cData4 :=
  (.fst cData11972)

def cData11974 : TypedFormula cData11661 :=
  (.eq cData11973 cData11682)

def cData11975 : TypedTerm cData11661 cData10 :=
  (.snd cData11972)

def cData11976 : TypedTerm cData11661 cData5 :=
  (.fst cData11975)

def cData11977 : TypedFormula cData11661 :=
  (.eq cData11976 cData11840)

def cData11978 : TypedTerm cData11843 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData11979 : TypedTerm cData11843 cData12 :=
  (.snd cData11978)

def cData11980 : TypedTerm cData11843 cData11 :=
  (.snd cData11979)

def cData11981 : TypedTerm cData11843 cData10 :=
  (.snd cData11980)

def cData11982 : TypedTerm cData11843 cData9 :=
  (.snd cData11981)

def cData11983 : TypedTerm cData11843 cData6 :=
  (.app cData11982 cData11848)

def cData11984 : TypedFormula cData11843 :=
  (.eq cData11983 cData11944)

def cData11985 : TypedFormula cData11843 :=
  (.imp cData11880 cData11984)

def cData11986 : TypedFormula cData11842 :=
  (.all cData16 cData11985)

def cData11987 : TypedFormula cData11661 :=
  (.all cData8 cData11986)

def cData11988 : TypedFormula cData11661 :=
  (.conj cData11977 cData11987)

def cData11989 : TypedFormula cData11661 :=
  (.conj cData11974 cData11988)

def cData11990 : TypedFormula cData11661 :=
  (.conj cData11971 cData11989)

def cData11991 : TypedFormula cData11661 :=
  (.conj cData11968 cData11990)

def cData11992 : TypedFormula cData11661 :=
  (.conj cData11684 cData11991)

def cData11993 : TypedFormula cData11619 :=
  (.ex cData5 cData11992)

def cData11994 : TypedFormula cData11619 :=
  (.conj cData11743 cData11993)

def cData11995 : TypedFormula cData11619 :=
  (.conj cData11965 cData11994)

def cData11996 : TypedTerm cData11619 cData105 :=
  (.bound (.succ .zero))

def cData11997 : TypedTerm cData11619 cData105 :=
  (.bound .zero)

def cData11998 : TypedFormula cData11619 :=
  (.eq cData11996 cData11997)

def cData11999 : TypedFormula cData11619 :=
  (.imp cData11995 cData11998)

def cData12000 : TypedFormula cData11619 :=
  (.imp cData11956 cData11999)

def cData12001 : TypedFormula cData11619 :=
  (.imp cData11688 cData12000)

def cData12002 : TypedFormula cData11619 :=
  (.imp cData11660 cData12001)

def cData12003 : TypedFormula cData1656 :=
  (.all cData105 cData12002)

def cData12004 : TypedFormula cData1330 :=
  (.all cData105 cData12003)

def cData12005 : List Ty :=
  [cData105, cData5, cData105, cData5, cData12, cData2]

def cData12006 : List Ty :=
  [cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12007 : List Ty :=
  [cData8, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12008 : List Ty :=
  [cData16, cData8, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12009 : TypedTerm cData12008 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData12010 : TypedTerm cData12008 cData11 :=
  (.snd cData12009)

def cData12011 : TypedTerm cData12008 cData10 :=
  (.snd cData12010)

def cData12012 : TypedTerm cData12008 cData9 :=
  (.snd cData12011)

def cData12013 : TypedTerm cData12008 cData8 :=
  (.bound (.succ .zero))

def cData12014 : TypedTerm cData12008 cData6 :=
  (.app cData12012 cData12013)

def cData12015 : List Ty :=
  [cData5, cData16, cData8, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12016 : TypedTerm cData12015 cData16 :=
  (.bound (.succ .zero))

def cData12017 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12018 : TypedTerm cData12017 cData15 :=
  (.bound .zero)

def cData12019 : TypedTerm cData12017 cData4 :=
  (.fst cData12018)

def cData12020 : TypedTerm cData12017 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData12021 : TypedTerm cData12017 cData4 :=
  .one

def cData12022 : TypedTerm cData12017 cData5 :=
  (.bound (.succ .zero))

def cData12023 : TypedTerm cData12017 cData4 :=
  (.fst cData12022)

def cData12024 : TypedTerm cData12017 cData5 :=
  (.snd cData12018)

def cData12025 : TypedTerm cData12017 cData4 :=
  (.fst cData12024)

def cData12026 : TypedTerm cData12017 cData4 :=
  (.star cData12025)

def cData12027 : TypedTerm cData12017 cData4 :=
  (.mul cData12023 cData12026)

def cData12028 : TypedTerm cData12017 cData4 :=
  (.snd cData12022)

def cData12029 : TypedTerm cData12017 cData4 :=
  (.snd cData12024)

def cData12030 : TypedTerm cData12017 cData4 :=
  (.star cData12029)

def cData12031 : TypedTerm cData12017 cData4 :=
  (.mul cData12028 cData12030)

def cData12032 : TypedTerm cData12017 cData4 :=
  (.add cData12027 cData12031)

def cData12033 : TypedTerm cData12017 cData4 :=
  (.add cData12021 cData12032)

def cData12034 : TypedTerm cData12017 cData4 :=
  (.mul cData12033 cData12033)

def cData12035 : TypedTerm cData12017 cData4 :=
  (.mul cData12034 cData12033)

def cData12036 : TypedTerm cData12017 cData4 :=
  (.neg cData12032)

def cData12037 : TypedTerm cData12017 cData4 :=
  (.add cData12021 cData12036)

def cData12038 : TypedTerm cData12017 cData4 :=
  (.mul cData12037 cData12037)

def cData12039 : TypedTerm cData12017 cData4 :=
  (.mul cData12038 cData12037)

def cData12040 : TypedTerm cData12017 cData4 :=
  (.inv cData12039)

def cData12041 : TypedTerm cData12017 cData4 :=
  (.ite cData12020 cData12035 cData12040)

def cData12042 : TypedTerm cData12017 cData4 :=
  (.mul cData12019 cData12041)

def cData12043 : TypedTerm cData12015 cData4 :=
  (.sum cData12016 cData12042)

def cData12044 : TypedTerm cData12008 cData6 :=
  (.lam cData12043)

def cData12045 : TypedFormula cData12008 :=
  (.eq cData12014 cData12044)

def cData12046 : TypedFormula cData12007 :=
  (.ex cData16 cData12045)

def cData12047 : TypedFormula cData12006 :=
  (.all cData8 cData12046)

def cData12048 : List Ty :=
  [cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12049 : TypedTerm cData12048 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData12050 : TypedTerm cData12048 cData11 :=
  (.snd cData12049)

def cData12051 : TypedTerm cData12048 cData10 :=
  (.snd cData12050)

def cData12052 : TypedTerm cData12048 cData5 :=
  (.fst cData12051)

def cData12053 : TypedTerm cData12048 cData4 :=
  (.fst cData12052)

def cData12054 : TypedTerm cData12048 cData4 :=
  (.star cData12053)

def cData12055 : TypedTerm cData12048 cData5 :=
  (.bound .zero)

def cData12056 : TypedTerm cData12048 cData4 :=
  (.fst cData12055)

def cData12057 : TypedTerm cData12048 cData4 :=
  (.mul cData12054 cData12056)

def cData12058 : TypedTerm cData12048 cData4 :=
  (.snd cData12052)

def cData12059 : TypedTerm cData12048 cData4 :=
  (.star cData12058)

def cData12060 : TypedTerm cData12048 cData4 :=
  (.snd cData12055)

def cData12061 : TypedTerm cData12048 cData4 :=
  (.mul cData12059 cData12060)

def cData12062 : TypedTerm cData12048 cData4 :=
  (.add cData12057 cData12061)

def cData12063 : TypedTerm cData12048 cData4 :=
  .zero

def cData12064 : TypedFormula cData12048 :=
  (.eq cData12062 cData12063)

def cData12065 : TypedTerm cData12048 cData4 :=
  (.mul cData12053 cData12060)

def cData12066 : TypedTerm cData12048 cData4 :=
  (.mul cData12058 cData12056)

def cData12067 : TypedTerm cData12048 cData4 :=
  (.neg cData12066)

def cData12068 : TypedTerm cData12048 cData4 :=
  (.add cData12065 cData12067)

def cData12069 : TypedTerm cData12048 cData4 :=
  (.fst cData12050)

def cData12070 : TypedFormula cData12048 :=
  (.eq cData12068 cData12069)

def cData12071 : TypedFormula cData12048 :=
  (.conj cData12064 cData12070)

def cData12072 : TypedTerm cData12048 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12073 : TypedFormula cData12048 :=
  (.eq cData12055 cData12072)

def cData12074 : TypedFormula cData12048 :=
  (.imp cData12071 cData12073)

def cData12075 : TypedFormula cData12006 :=
  (.all cData5 cData12074)

def cData12076 : TypedTerm cData12008 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12077 : TypedTerm cData12008 cData12 :=
  (.snd cData12076)

def cData12078 : TypedTerm cData12008 cData11 :=
  (.snd cData12077)

def cData12079 : TypedTerm cData12008 cData10 :=
  (.snd cData12078)

def cData12080 : TypedTerm cData12008 cData9 :=
  (.snd cData12079)

def cData12081 : TypedTerm cData12008 cData6 :=
  (.app cData12080 cData12013)

def cData12082 : TypedFormula cData12008 :=
  (.eq cData12081 cData12044)

def cData12083 : TypedFormula cData12007 :=
  (.ex cData16 cData12082)

def cData12084 : TypedFormula cData12006 :=
  (.all cData8 cData12083)

def cData12085 : TypedTerm cData12006 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData12086 : TypedTerm cData12006 cData7 :=
  (.fst cData12085)

def cData12087 : List Ty :=
  [cData5, cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12088 : TypedTerm cData12087 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData12089 : TypedTerm cData12087 cData4 :=
  .one

def cData12090 : TypedTerm cData12087 cData5 :=
  (.bound (.succ .zero))

def cData12091 : TypedTerm cData12087 cData4 :=
  (.fst cData12090)

def cData12092 : TypedTerm cData12087 cData5 :=
  (.bound .zero)

def cData12093 : TypedTerm cData12087 cData4 :=
  (.fst cData12092)

def cData12094 : TypedTerm cData12087 cData4 :=
  (.star cData12093)

def cData12095 : TypedTerm cData12087 cData4 :=
  (.mul cData12091 cData12094)

def cData12096 : TypedTerm cData12087 cData4 :=
  (.snd cData12090)

def cData12097 : TypedTerm cData12087 cData4 :=
  (.snd cData12092)

def cData12098 : TypedTerm cData12087 cData4 :=
  (.star cData12097)

def cData12099 : TypedTerm cData12087 cData4 :=
  (.mul cData12096 cData12098)

def cData12100 : TypedTerm cData12087 cData4 :=
  (.add cData12095 cData12099)

def cData12101 : TypedTerm cData12087 cData4 :=
  (.add cData12089 cData12100)

def cData12102 : TypedTerm cData12087 cData4 :=
  (.mul cData12101 cData12101)

def cData12103 : TypedTerm cData12087 cData4 :=
  (.mul cData12102 cData12101)

def cData12104 : TypedTerm cData12087 cData4 :=
  (.neg cData12100)

def cData12105 : TypedTerm cData12087 cData4 :=
  (.add cData12089 cData12104)

def cData12106 : TypedTerm cData12087 cData4 :=
  (.mul cData12105 cData12105)

def cData12107 : TypedTerm cData12087 cData4 :=
  (.mul cData12106 cData12105)

def cData12108 : TypedTerm cData12087 cData4 :=
  (.inv cData12107)

def cData12109 : TypedTerm cData12087 cData4 :=
  (.ite cData12088 cData12103 cData12108)

def cData12110 : TypedTerm cData12048 cData6 :=
  (.lam cData12109)

def cData12111 : TypedTerm cData12006 cData7 :=
  (.lam cData12110)

def cData12112 : TypedFormula cData12006 :=
  (.eq cData12086 cData12111)

def cData12113 : TypedTerm cData12006 cData11 :=
  (.snd cData12085)

def cData12114 : TypedTerm cData12006 cData4 :=
  (.fst cData12113)

def cData12115 : TypedTerm cData12006 cData4 :=
  (.star cData12114)

def cData12116 : TypedTerm cData12006 cData4 :=
  (.mul cData12115 cData12114)

def cData12117 : TypedTerm cData12006 cData4 :=
  .one

def cData12118 : TypedFormula cData12006 :=
  (.eq cData12116 cData12117)

def cData12119 : TypedTerm cData12006 cData10 :=
  (.snd cData12113)

def cData12120 : TypedTerm cData12006 cData5 :=
  (.fst cData12119)

def cData12121 : TypedTerm cData12006 cData4 :=
  (.fst cData12120)

def cData12122 : TypedTerm cData12006 cData4 :=
  (.star cData12121)

def cData12123 : TypedTerm cData12006 cData4 :=
  (.mul cData12122 cData12121)

def cData12124 : TypedTerm cData12006 cData4 :=
  (.snd cData12120)

def cData12125 : TypedTerm cData12006 cData4 :=
  (.star cData12124)

def cData12126 : TypedTerm cData12006 cData4 :=
  (.mul cData12125 cData12124)

def cData12127 : TypedTerm cData12006 cData4 :=
  (.add cData12123 cData12126)

def cData12128 : TypedFormula cData12006 :=
  (.eq cData12127 cData12117)

def cData12129 : TypedFormula cData12006 :=
  (.conj cData12118 cData12128)

def cData12130 : TypedFormula cData12006 :=
  (.conj cData12112 cData12129)

def cData12131 : TypedTerm cData12048 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData12132 : TypedTerm cData12048 cData7 :=
  (.fst cData12131)

def cData12133 : List Ty :=
  [cData5, cData5, cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12134 : TypedTerm cData12133 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData12135 : TypedTerm cData12133 cData7 :=
  (.fst cData12134)

def cData12136 : TypedTerm cData12133 cData11 :=
  (.snd cData12134)

def cData12137 : TypedTerm cData12133 cData10 :=
  (.snd cData12136)

def cData12138 : TypedTerm cData12133 cData5 :=
  (.fst cData12137)

def cData12139 : TypedTerm cData12133 cData4 :=
  (.fst cData12138)

def cData12140 : TypedTerm cData12133 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData12141 : TypedTerm cData12133 cData4 :=
  (.fst cData12140)

def cData12142 : TypedTerm cData12133 cData4 :=
  (.star cData12141)

def cData12143 : TypedTerm cData12133 cData4 :=
  (.mul cData12139 cData12142)

def cData12144 : TypedTerm cData12133 cData4 :=
  (.star cData12139)

def cData12145 : TypedTerm cData12133 cData4 :=
  (.mul cData12141 cData12144)

def cData12146 : TypedTerm cData12133 cData4 :=
  (.neg cData12145)

def cData12147 : TypedTerm cData12133 cData4 :=
  (.add cData12143 cData12146)

def cData12148 : TypedTerm cData12133 cData4 :=
  (.snd cData12138)

def cData12149 : TypedTerm cData12133 cData4 :=
  (.snd cData12140)

def cData12150 : TypedTerm cData12133 cData4 :=
  (.star cData12149)

def cData12151 : TypedTerm cData12133 cData4 :=
  (.mul cData12148 cData12150)

def cData12152 : TypedTerm cData12133 cData4 :=
  (.star cData12148)

def cData12153 : TypedTerm cData12133 cData4 :=
  (.mul cData12149 cData12152)

def cData12154 : TypedTerm cData12133 cData4 :=
  (.neg cData12153)

def cData12155 : TypedTerm cData12133 cData4 :=
  (.add cData12151 cData12154)

def cData12156 : TypedTerm cData12133 cData4 :=
  (.add cData12147 cData12155)

def cData12157 : TypedTerm cData12133 cData4 :=
  (.add cData12147 cData12156)

def cData12158 : TypedTerm cData12133 cData5 :=
  (.bound (.succ .zero))

def cData12159 : TypedTerm cData12133 cData4 :=
  (.fst cData12158)

def cData12160 : TypedTerm cData12133 cData4 :=
  (.mul cData12157 cData12159)

def cData12161 : TypedTerm cData12133 cData4 :=
  (.mul cData12139 cData12150)

def cData12162 : TypedTerm cData12133 cData4 :=
  (.mul cData12141 cData12152)

def cData12163 : TypedTerm cData12133 cData4 :=
  (.neg cData12162)

def cData12164 : TypedTerm cData12133 cData4 :=
  (.add cData12161 cData12163)

def cData12165 : TypedTerm cData12133 cData4 :=
  (.snd cData12158)

def cData12166 : TypedTerm cData12133 cData4 :=
  (.mul cData12164 cData12165)

def cData12167 : TypedTerm cData12133 cData4 :=
  (.add cData12160 cData12166)

def cData12168 : TypedTerm cData12133 cData4 :=
  (.mul cData12148 cData12142)

def cData12169 : TypedTerm cData12133 cData4 :=
  (.mul cData12149 cData12144)

def cData12170 : TypedTerm cData12133 cData4 :=
  (.neg cData12169)

def cData12171 : TypedTerm cData12133 cData4 :=
  (.add cData12168 cData12170)

def cData12172 : TypedTerm cData12133 cData4 :=
  (.mul cData12171 cData12159)

def cData12173 : TypedTerm cData12133 cData4 :=
  (.add cData12155 cData12156)

def cData12174 : TypedTerm cData12133 cData4 :=
  (.mul cData12173 cData12165)

def cData12175 : TypedTerm cData12133 cData4 :=
  (.add cData12172 cData12174)

def cData12176 : TypedTerm cData12133 cData5 :=
  (.pair cData12167 cData12175)

def cData12177 : TypedTerm cData12133 cData6 :=
  (.app cData12135 cData12176)

def cData12178 : TypedTerm cData12133 cData5 :=
  (.bound .zero)

def cData12179 : TypedTerm cData12133 cData4 :=
  (.fst cData12178)

def cData12180 : TypedTerm cData12133 cData4 :=
  (.mul cData12157 cData12179)

def cData12181 : TypedTerm cData12133 cData4 :=
  (.snd cData12178)

def cData12182 : TypedTerm cData12133 cData4 :=
  (.mul cData12164 cData12181)

def cData12183 : TypedTerm cData12133 cData4 :=
  (.add cData12180 cData12182)

def cData12184 : TypedTerm cData12133 cData4 :=
  (.mul cData12171 cData12179)

def cData12185 : TypedTerm cData12133 cData4 :=
  (.mul cData12173 cData12181)

def cData12186 : TypedTerm cData12133 cData4 :=
  (.add cData12184 cData12185)

def cData12187 : TypedTerm cData12133 cData5 :=
  (.pair cData12183 cData12186)

def cData12188 : TypedTerm cData12133 cData4 :=
  (.app cData12177 cData12187)

def cData12189 : TypedTerm cData12087 cData6 :=
  (.lam cData12188)

def cData12190 : TypedTerm cData12048 cData7 :=
  (.lam cData12189)

def cData12191 : TypedFormula cData12048 :=
  (.eq cData12132 cData12190)

def cData12192 : TypedTerm cData12048 cData12 :=
  (.snd cData12131)

def cData12193 : TypedTerm cData12048 cData7 :=
  (.fst cData12192)

def cData12194 : TypedFormula cData12048 :=
  (.eq cData12193 cData12132)

def cData12195 : TypedTerm cData12048 cData11 :=
  (.snd cData12192)

def cData12196 : TypedTerm cData12048 cData4 :=
  (.fst cData12195)

def cData12197 : TypedFormula cData12048 :=
  (.eq cData12196 cData12069)

def cData12198 : TypedTerm cData12048 cData10 :=
  (.snd cData12195)

def cData12199 : TypedTerm cData12048 cData5 :=
  (.fst cData12198)

def cData12200 : TypedTerm cData12048 cData4 :=
  (.star cData12056)

def cData12201 : TypedTerm cData12048 cData4 :=
  (.mul cData12053 cData12200)

def cData12202 : TypedTerm cData12048 cData4 :=
  (.mul cData12056 cData12054)

def cData12203 : TypedTerm cData12048 cData4 :=
  (.neg cData12202)

def cData12204 : TypedTerm cData12048 cData4 :=
  (.add cData12201 cData12203)

def cData12205 : TypedTerm cData12048 cData4 :=
  (.star cData12060)

def cData12206 : TypedTerm cData12048 cData4 :=
  (.mul cData12058 cData12205)

def cData12207 : TypedTerm cData12048 cData4 :=
  (.mul cData12060 cData12059)

def cData12208 : TypedTerm cData12048 cData4 :=
  (.neg cData12207)

def cData12209 : TypedTerm cData12048 cData4 :=
  (.add cData12206 cData12208)

def cData12210 : TypedTerm cData12048 cData4 :=
  (.add cData12204 cData12209)

def cData12211 : TypedTerm cData12048 cData4 :=
  (.add cData12204 cData12210)

def cData12212 : TypedTerm cData12048 cData4 :=
  (.mul cData12211 cData12053)

def cData12213 : TypedTerm cData12048 cData4 :=
  (.mul cData12053 cData12205)

def cData12214 : TypedTerm cData12048 cData4 :=
  (.mul cData12056 cData12059)

def cData12215 : TypedTerm cData12048 cData4 :=
  (.neg cData12214)

def cData12216 : TypedTerm cData12048 cData4 :=
  (.add cData12213 cData12215)

def cData12217 : TypedTerm cData12048 cData4 :=
  (.mul cData12216 cData12058)

def cData12218 : TypedTerm cData12048 cData4 :=
  (.add cData12212 cData12217)

def cData12219 : TypedTerm cData12048 cData4 :=
  (.mul cData12058 cData12200)

def cData12220 : TypedTerm cData12048 cData4 :=
  (.mul cData12060 cData12054)

def cData12221 : TypedTerm cData12048 cData4 :=
  (.neg cData12220)

def cData12222 : TypedTerm cData12048 cData4 :=
  (.add cData12219 cData12221)

def cData12223 : TypedTerm cData12048 cData4 :=
  (.mul cData12222 cData12053)

def cData12224 : TypedTerm cData12048 cData4 :=
  (.add cData12209 cData12210)

def cData12225 : TypedTerm cData12048 cData4 :=
  (.mul cData12224 cData12058)

def cData12226 : TypedTerm cData12048 cData4 :=
  (.add cData12223 cData12225)

def cData12227 : TypedTerm cData12048 cData5 :=
  (.pair cData12218 cData12226)

def cData12228 : TypedFormula cData12048 :=
  (.eq cData12199 cData12227)

def cData12229 : List Ty :=
  [cData8, cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12230 : List Ty :=
  [cData16, cData8, cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12231 : TypedTerm cData12230 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData12232 : TypedTerm cData12230 cData11 :=
  (.snd cData12231)

def cData12233 : TypedTerm cData12230 cData10 :=
  (.snd cData12232)

def cData12234 : TypedTerm cData12230 cData9 :=
  (.snd cData12233)

def cData12235 : TypedTerm cData12230 cData8 :=
  (.bound (.succ .zero))

def cData12236 : TypedTerm cData12230 cData6 :=
  (.app cData12234 cData12235)

def cData12237 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12238 : TypedTerm cData12237 cData16 :=
  (.bound (.succ .zero))

def cData12239 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData105, cData5, cData105, cData5, cData12, cData2]

def cData12240 : TypedTerm cData12239 cData15 :=
  (.bound .zero)

def cData12241 : TypedTerm cData12239 cData4 :=
  (.fst cData12240)

def cData12242 : TypedTerm cData12239 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData12243 : TypedTerm cData12239 cData4 :=
  .one

def cData12244 : TypedTerm cData12239 cData5 :=
  (.bound (.succ .zero))

def cData12245 : TypedTerm cData12239 cData4 :=
  (.fst cData12244)

def cData12246 : TypedTerm cData12239 cData5 :=
  (.snd cData12240)

def cData12247 : TypedTerm cData12239 cData4 :=
  (.fst cData12246)

def cData12248 : TypedTerm cData12239 cData4 :=
  (.star cData12247)

def cData12249 : TypedTerm cData12239 cData4 :=
  (.mul cData12245 cData12248)

def cData12250 : TypedTerm cData12239 cData4 :=
  (.snd cData12244)

def cData12251 : TypedTerm cData12239 cData4 :=
  (.snd cData12246)

def cData12252 : TypedTerm cData12239 cData4 :=
  (.star cData12251)

def cData12253 : TypedTerm cData12239 cData4 :=
  (.mul cData12250 cData12252)

def cData12254 : TypedTerm cData12239 cData4 :=
  (.add cData12249 cData12253)

def cData12255 : TypedTerm cData12239 cData4 :=
  (.add cData12243 cData12254)

def cData12256 : TypedTerm cData12239 cData4 :=
  (.mul cData12255 cData12255)

def cData12257 : TypedTerm cData12239 cData4 :=
  (.mul cData12256 cData12255)

def cData12258 : TypedTerm cData12239 cData4 :=
  (.neg cData12254)

def cData12259 : TypedTerm cData12239 cData4 :=
  (.add cData12243 cData12258)

def cData12260 : TypedTerm cData12239 cData4 :=
  (.mul cData12259 cData12259)

def cData12261 : TypedTerm cData12239 cData4 :=
  (.mul cData12260 cData12259)

def cData12262 : TypedTerm cData12239 cData4 :=
  (.inv cData12261)

def cData12263 : TypedTerm cData12239 cData4 :=
  (.ite cData12242 cData12257 cData12262)

def cData12264 : TypedTerm cData12239 cData4 :=
  (.mul cData12241 cData12263)

def cData12265 : TypedTerm cData12237 cData4 :=
  (.sum cData12238 cData12264)

def cData12266 : TypedTerm cData12230 cData6 :=
  (.lam cData12265)

def cData12267 : TypedFormula cData12230 :=
  (.eq cData12236 cData12266)

def cData12268 : TypedTerm cData12230 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData12269 : TypedTerm cData12230 cData12 :=
  (.snd cData12268)

def cData12270 : TypedTerm cData12230 cData11 :=
  (.snd cData12269)

def cData12271 : TypedTerm cData12230 cData10 :=
  (.snd cData12270)

def cData12272 : TypedTerm cData12230 cData9 :=
  (.snd cData12271)

def cData12273 : TypedTerm cData12230 cData6 :=
  (.app cData12272 cData12235)

def cData12274 : TypedTerm cData12239 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData12275 : TypedTerm cData12239 cData11 :=
  (.snd cData12274)

def cData12276 : TypedTerm cData12239 cData10 :=
  (.snd cData12275)

def cData12277 : TypedTerm cData12239 cData5 :=
  (.fst cData12276)

def cData12278 : TypedTerm cData12239 cData4 :=
  (.fst cData12277)

def cData12279 : TypedTerm cData12239 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData12280 : TypedTerm cData12239 cData4 :=
  (.fst cData12279)

def cData12281 : TypedTerm cData12239 cData4 :=
  (.star cData12280)

def cData12282 : TypedTerm cData12239 cData4 :=
  (.mul cData12278 cData12281)

def cData12283 : TypedTerm cData12239 cData4 :=
  (.star cData12278)

def cData12284 : TypedTerm cData12239 cData4 :=
  (.mul cData12280 cData12283)

def cData12285 : TypedTerm cData12239 cData4 :=
  (.neg cData12284)

def cData12286 : TypedTerm cData12239 cData4 :=
  (.add cData12282 cData12285)

def cData12287 : TypedTerm cData12239 cData4 :=
  (.snd cData12277)

def cData12288 : TypedTerm cData12239 cData4 :=
  (.snd cData12279)

def cData12289 : TypedTerm cData12239 cData4 :=
  (.star cData12288)

def cData12290 : TypedTerm cData12239 cData4 :=
  (.mul cData12287 cData12289)

def cData12291 : TypedTerm cData12239 cData4 :=
  (.star cData12287)

def cData12292 : TypedTerm cData12239 cData4 :=
  (.mul cData12288 cData12291)

def cData12293 : TypedTerm cData12239 cData4 :=
  (.neg cData12292)

def cData12294 : TypedTerm cData12239 cData4 :=
  (.add cData12290 cData12293)

def cData12295 : TypedTerm cData12239 cData4 :=
  (.add cData12286 cData12294)

def cData12296 : TypedTerm cData12239 cData4 :=
  (.add cData12286 cData12295)

def cData12297 : TypedTerm cData12239 cData4 :=
  (.mul cData12296 cData12247)

def cData12298 : TypedTerm cData12239 cData4 :=
  (.mul cData12278 cData12289)

def cData12299 : TypedTerm cData12239 cData4 :=
  (.mul cData12280 cData12291)

def cData12300 : TypedTerm cData12239 cData4 :=
  (.neg cData12299)

def cData12301 : TypedTerm cData12239 cData4 :=
  (.add cData12298 cData12300)

def cData12302 : TypedTerm cData12239 cData4 :=
  (.mul cData12301 cData12251)

def cData12303 : TypedTerm cData12239 cData4 :=
  (.add cData12297 cData12302)

def cData12304 : TypedTerm cData12239 cData4 :=
  (.mul cData12287 cData12281)

def cData12305 : TypedTerm cData12239 cData4 :=
  (.mul cData12288 cData12283)

def cData12306 : TypedTerm cData12239 cData4 :=
  (.neg cData12305)

def cData12307 : TypedTerm cData12239 cData4 :=
  (.add cData12304 cData12306)

def cData12308 : TypedTerm cData12239 cData4 :=
  (.mul cData12307 cData12247)

def cData12309 : TypedTerm cData12239 cData4 :=
  (.add cData12294 cData12295)

def cData12310 : TypedTerm cData12239 cData4 :=
  (.mul cData12309 cData12251)

def cData12311 : TypedTerm cData12239 cData4 :=
  (.add cData12308 cData12310)

def cData12312 : TypedTerm cData12239 cData5 :=
  (.pair cData12303 cData12311)

def cData12313 : TypedTerm cData12239 cData4 :=
  (.fst cData12312)

def cData12314 : TypedTerm cData12239 cData4 :=
  (.star cData12313)

def cData12315 : TypedTerm cData12239 cData4 :=
  (.mul cData12245 cData12314)

def cData12316 : TypedTerm cData12239 cData4 :=
  (.snd cData12312)

def cData12317 : TypedTerm cData12239 cData4 :=
  (.star cData12316)

def cData12318 : TypedTerm cData12239 cData4 :=
  (.mul cData12250 cData12317)

def cData12319 : TypedTerm cData12239 cData4 :=
  (.add cData12315 cData12318)

def cData12320 : TypedTerm cData12239 cData4 :=
  (.add cData12243 cData12319)

def cData12321 : TypedTerm cData12239 cData4 :=
  (.mul cData12320 cData12320)

def cData12322 : TypedTerm cData12239 cData4 :=
  (.mul cData12321 cData12320)

def cData12323 : TypedTerm cData12239 cData4 :=
  (.neg cData12319)

def cData12324 : TypedTerm cData12239 cData4 :=
  (.add cData12243 cData12323)

def cData12325 : TypedTerm cData12239 cData4 :=
  (.mul cData12324 cData12324)

def cData12326 : TypedTerm cData12239 cData4 :=
  (.mul cData12325 cData12324)

def cData12327 : TypedTerm cData12239 cData4 :=
  (.inv cData12326)

def cData12328 : TypedTerm cData12239 cData4 :=
  (.ite cData12242 cData12322 cData12327)

def cData12329 : TypedTerm cData12239 cData4 :=
  (.mul cData12241 cData12328)

def cData12330 : TypedTerm cData12237 cData4 :=
  (.sum cData12238 cData12329)

def cData12331 : TypedTerm cData12230 cData6 :=
  (.lam cData12330)

def cData12332 : TypedFormula cData12230 :=
  (.eq cData12273 cData12331)

def cData12333 : TypedFormula cData12230 :=
  (.imp cData12267 cData12332)

def cData12334 : TypedFormula cData12229 :=
  (.all cData16 cData12333)

def cData12335 : TypedFormula cData12048 :=
  (.all cData8 cData12334)

def cData12336 : TypedFormula cData12048 :=
  (.conj cData12228 cData12335)

def cData12337 : TypedFormula cData12048 :=
  (.conj cData12197 cData12336)

def cData12338 : TypedFormula cData12048 :=
  (.conj cData12194 cData12337)

def cData12339 : TypedFormula cData12048 :=
  (.conj cData12191 cData12338)

def cData12340 : TypedFormula cData12048 :=
  (.conj cData12071 cData12339)

def cData12341 : TypedFormula cData12006 :=
  (.ex cData5 cData12340)

def cData12342 : TypedFormula cData12006 :=
  (.conj cData12130 cData12341)

def cData12343 : TypedFormula cData12006 :=
  (.conj cData12084 cData12342)

def cData12344 : TypedTerm cData12008 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData12345 : TypedTerm cData12008 cData12 :=
  (.snd cData12344)

def cData12346 : TypedTerm cData12008 cData11 :=
  (.snd cData12345)

def cData12347 : TypedTerm cData12008 cData10 :=
  (.snd cData12346)

def cData12348 : TypedTerm cData12008 cData9 :=
  (.snd cData12347)

def cData12349 : TypedTerm cData12008 cData6 :=
  (.app cData12348 cData12013)

def cData12350 : TypedFormula cData12008 :=
  (.eq cData12349 cData12044)

def cData12351 : TypedFormula cData12007 :=
  (.ex cData16 cData12350)

def cData12352 : TypedFormula cData12006 :=
  (.all cData8 cData12351)

def cData12353 : TypedTerm cData12048 cData105 :=
  (.bound (.succ .zero))

def cData12354 : TypedTerm cData12048 cData7 :=
  (.fst cData12353)

def cData12355 : TypedFormula cData12048 :=
  (.eq cData12354 cData12190)

def cData12356 : TypedTerm cData12048 cData12 :=
  (.snd cData12353)

def cData12357 : TypedTerm cData12048 cData7 :=
  (.fst cData12356)

def cData12358 : TypedFormula cData12048 :=
  (.eq cData12357 cData12354)

def cData12359 : TypedTerm cData12048 cData11 :=
  (.snd cData12356)

def cData12360 : TypedTerm cData12048 cData4 :=
  (.fst cData12359)

def cData12361 : TypedFormula cData12048 :=
  (.eq cData12360 cData12069)

def cData12362 : TypedTerm cData12048 cData10 :=
  (.snd cData12359)

def cData12363 : TypedTerm cData12048 cData5 :=
  (.fst cData12362)

def cData12364 : TypedFormula cData12048 :=
  (.eq cData12363 cData12227)

def cData12365 : TypedTerm cData12230 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12366 : TypedTerm cData12230 cData12 :=
  (.snd cData12365)

def cData12367 : TypedTerm cData12230 cData11 :=
  (.snd cData12366)

def cData12368 : TypedTerm cData12230 cData10 :=
  (.snd cData12367)

def cData12369 : TypedTerm cData12230 cData9 :=
  (.snd cData12368)

def cData12370 : TypedTerm cData12230 cData6 :=
  (.app cData12369 cData12235)

def cData12371 : TypedFormula cData12230 :=
  (.eq cData12370 cData12331)

def cData12372 : TypedFormula cData12230 :=
  (.imp cData12267 cData12371)

def cData12373 : TypedFormula cData12229 :=
  (.all cData16 cData12372)

def cData12374 : TypedFormula cData12048 :=
  (.all cData8 cData12373)

def cData12375 : TypedFormula cData12048 :=
  (.conj cData12364 cData12374)

def cData12376 : TypedFormula cData12048 :=
  (.conj cData12361 cData12375)

def cData12377 : TypedFormula cData12048 :=
  (.conj cData12358 cData12376)

def cData12378 : TypedFormula cData12048 :=
  (.conj cData12355 cData12377)

def cData12379 : TypedFormula cData12048 :=
  (.conj cData12071 cData12378)

def cData12380 : TypedFormula cData12006 :=
  (.ex cData5 cData12379)

def cData12381 : TypedFormula cData12006 :=
  (.conj cData12130 cData12380)

def cData12382 : TypedFormula cData12006 :=
  (.conj cData12352 cData12381)

def cData12383 : TypedTerm cData12006 cData105 :=
  (.bound (.succ .zero))

def cData12384 : TypedTerm cData12006 cData105 :=
  (.bound .zero)

def cData12385 : TypedFormula cData12006 :=
  (.eq cData12383 cData12384)

def cData12386 : TypedFormula cData12006 :=
  (.imp cData12382 cData12385)

def cData12387 : TypedFormula cData12006 :=
  (.imp cData12343 cData12386)

def cData12388 : TypedFormula cData12006 :=
  (.imp cData12075 cData12387)

def cData12389 : TypedFormula cData12006 :=
  (.imp cData12047 cData12388)

def cData12390 : TypedFormula cData12005 :=
  (.all cData105 cData12389)

def cData12391 : TypedFormula cData1375 :=
  (.all cData105 cData12390)

def cData12392 : TypedFormula cData1330 :=
  (.all cData5 cData12391)

def cData12393 : List Ty :=
  [cData12, cData105, cData5, cData12, cData2]

def cData12394 : List Ty :=
  [cData5, cData12, cData105, cData5, cData12, cData2]

def cData12395 : List Ty :=
  [cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12396 : List Ty :=
  [cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12397 : List Ty :=
  [cData8, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12398 : List Ty :=
  [cData16, cData8, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12399 : TypedTerm cData12398 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData12400 : TypedTerm cData12398 cData11 :=
  (.snd cData12399)

def cData12401 : TypedTerm cData12398 cData10 :=
  (.snd cData12400)

def cData12402 : TypedTerm cData12398 cData9 :=
  (.snd cData12401)

def cData12403 : TypedTerm cData12398 cData8 :=
  (.bound (.succ .zero))

def cData12404 : TypedTerm cData12398 cData6 :=
  (.app cData12402 cData12403)

def cData12405 : List Ty :=
  [cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12406 : TypedTerm cData12405 cData16 :=
  (.bound (.succ .zero))

def cData12407 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12408 : TypedTerm cData12407 cData15 :=
  (.bound .zero)

def cData12409 : TypedTerm cData12407 cData4 :=
  (.fst cData12408)

def cData12410 : TypedTerm cData12407 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData12411 : TypedTerm cData12407 cData4 :=
  .one

def cData12412 : TypedTerm cData12407 cData5 :=
  (.bound (.succ .zero))

def cData12413 : TypedTerm cData12407 cData4 :=
  (.fst cData12412)

def cData12414 : TypedTerm cData12407 cData5 :=
  (.snd cData12408)

def cData12415 : TypedTerm cData12407 cData4 :=
  (.fst cData12414)

def cData12416 : TypedTerm cData12407 cData4 :=
  (.star cData12415)

def cData12417 : TypedTerm cData12407 cData4 :=
  (.mul cData12413 cData12416)

def cData12418 : TypedTerm cData12407 cData4 :=
  (.snd cData12412)

def cData12419 : TypedTerm cData12407 cData4 :=
  (.snd cData12414)

def cData12420 : TypedTerm cData12407 cData4 :=
  (.star cData12419)

def cData12421 : TypedTerm cData12407 cData4 :=
  (.mul cData12418 cData12420)

def cData12422 : TypedTerm cData12407 cData4 :=
  (.add cData12417 cData12421)

def cData12423 : TypedTerm cData12407 cData4 :=
  (.add cData12411 cData12422)

def cData12424 : TypedTerm cData12407 cData4 :=
  (.mul cData12423 cData12423)

def cData12425 : TypedTerm cData12407 cData4 :=
  (.mul cData12424 cData12423)

def cData12426 : TypedTerm cData12407 cData4 :=
  (.neg cData12422)

def cData12427 : TypedTerm cData12407 cData4 :=
  (.add cData12411 cData12426)

def cData12428 : TypedTerm cData12407 cData4 :=
  (.mul cData12427 cData12427)

def cData12429 : TypedTerm cData12407 cData4 :=
  (.mul cData12428 cData12427)

def cData12430 : TypedTerm cData12407 cData4 :=
  (.inv cData12429)

def cData12431 : TypedTerm cData12407 cData4 :=
  (.ite cData12410 cData12425 cData12430)

def cData12432 : TypedTerm cData12407 cData4 :=
  (.mul cData12409 cData12431)

def cData12433 : TypedTerm cData12405 cData4 :=
  (.sum cData12406 cData12432)

def cData12434 : TypedTerm cData12398 cData6 :=
  (.lam cData12433)

def cData12435 : TypedFormula cData12398 :=
  (.eq cData12404 cData12434)

def cData12436 : TypedFormula cData12397 :=
  (.ex cData16 cData12435)

def cData12437 : TypedFormula cData12396 :=
  (.all cData8 cData12436)

def cData12438 : List Ty :=
  [cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12439 : TypedTerm cData12438 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData12440 : TypedTerm cData12438 cData11 :=
  (.snd cData12439)

def cData12441 : TypedTerm cData12438 cData10 :=
  (.snd cData12440)

def cData12442 : TypedTerm cData12438 cData5 :=
  (.fst cData12441)

def cData12443 : TypedTerm cData12438 cData4 :=
  (.fst cData12442)

def cData12444 : TypedTerm cData12438 cData4 :=
  (.star cData12443)

def cData12445 : TypedTerm cData12438 cData5 :=
  (.bound .zero)

def cData12446 : TypedTerm cData12438 cData4 :=
  (.fst cData12445)

def cData12447 : TypedTerm cData12438 cData4 :=
  (.mul cData12444 cData12446)

def cData12448 : TypedTerm cData12438 cData4 :=
  (.snd cData12442)

def cData12449 : TypedTerm cData12438 cData4 :=
  (.star cData12448)

def cData12450 : TypedTerm cData12438 cData4 :=
  (.snd cData12445)

def cData12451 : TypedTerm cData12438 cData4 :=
  (.mul cData12449 cData12450)

def cData12452 : TypedTerm cData12438 cData4 :=
  (.add cData12447 cData12451)

def cData12453 : TypedTerm cData12438 cData4 :=
  .zero

def cData12454 : TypedFormula cData12438 :=
  (.eq cData12452 cData12453)

def cData12455 : TypedTerm cData12438 cData4 :=
  (.mul cData12443 cData12450)

def cData12456 : TypedTerm cData12438 cData4 :=
  (.mul cData12448 cData12446)

def cData12457 : TypedTerm cData12438 cData4 :=
  (.neg cData12456)

def cData12458 : TypedTerm cData12438 cData4 :=
  (.add cData12455 cData12457)

def cData12459 : TypedTerm cData12438 cData4 :=
  (.fst cData12440)

def cData12460 : TypedFormula cData12438 :=
  (.eq cData12458 cData12459)

def cData12461 : TypedFormula cData12438 :=
  (.conj cData12454 cData12460)

def cData12462 : TypedTerm cData12438 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12463 : TypedFormula cData12438 :=
  (.eq cData12445 cData12462)

def cData12464 : TypedFormula cData12438 :=
  (.imp cData12461 cData12463)

def cData12465 : TypedFormula cData12396 :=
  (.all cData5 cData12464)

def cData12466 : TypedTerm cData12398 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12467 : TypedTerm cData12398 cData12 :=
  (.snd cData12466)

def cData12468 : TypedTerm cData12398 cData11 :=
  (.snd cData12467)

def cData12469 : TypedTerm cData12398 cData10 :=
  (.snd cData12468)

def cData12470 : TypedTerm cData12398 cData9 :=
  (.snd cData12469)

def cData12471 : TypedTerm cData12398 cData6 :=
  (.app cData12470 cData12403)

def cData12472 : TypedFormula cData12398 :=
  (.eq cData12471 cData12434)

def cData12473 : TypedFormula cData12397 :=
  (.ex cData16 cData12472)

def cData12474 : TypedFormula cData12396 :=
  (.all cData8 cData12473)

def cData12475 : TypedTerm cData12396 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12476 : TypedTerm cData12396 cData7 :=
  (.fst cData12475)

def cData12477 : List Ty :=
  [cData5, cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12478 : TypedTerm cData12477 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData12479 : TypedTerm cData12477 cData4 :=
  .one

def cData12480 : TypedTerm cData12477 cData5 :=
  (.bound (.succ .zero))

def cData12481 : TypedTerm cData12477 cData4 :=
  (.fst cData12480)

def cData12482 : TypedTerm cData12477 cData5 :=
  (.bound .zero)

def cData12483 : TypedTerm cData12477 cData4 :=
  (.fst cData12482)

def cData12484 : TypedTerm cData12477 cData4 :=
  (.star cData12483)

def cData12485 : TypedTerm cData12477 cData4 :=
  (.mul cData12481 cData12484)

def cData12486 : TypedTerm cData12477 cData4 :=
  (.snd cData12480)

def cData12487 : TypedTerm cData12477 cData4 :=
  (.snd cData12482)

def cData12488 : TypedTerm cData12477 cData4 :=
  (.star cData12487)

def cData12489 : TypedTerm cData12477 cData4 :=
  (.mul cData12486 cData12488)

def cData12490 : TypedTerm cData12477 cData4 :=
  (.add cData12485 cData12489)

def cData12491 : TypedTerm cData12477 cData4 :=
  (.add cData12479 cData12490)

def cData12492 : TypedTerm cData12477 cData4 :=
  (.mul cData12491 cData12491)

def cData12493 : TypedTerm cData12477 cData4 :=
  (.mul cData12492 cData12491)

def cData12494 : TypedTerm cData12477 cData4 :=
  (.neg cData12490)

def cData12495 : TypedTerm cData12477 cData4 :=
  (.add cData12479 cData12494)

def cData12496 : TypedTerm cData12477 cData4 :=
  (.mul cData12495 cData12495)

def cData12497 : TypedTerm cData12477 cData4 :=
  (.mul cData12496 cData12495)

def cData12498 : TypedTerm cData12477 cData4 :=
  (.inv cData12497)

def cData12499 : TypedTerm cData12477 cData4 :=
  (.ite cData12478 cData12493 cData12498)

def cData12500 : TypedTerm cData12438 cData6 :=
  (.lam cData12499)

def cData12501 : TypedTerm cData12396 cData7 :=
  (.lam cData12500)

def cData12502 : TypedFormula cData12396 :=
  (.eq cData12476 cData12501)

def cData12503 : TypedTerm cData12396 cData11 :=
  (.snd cData12475)

def cData12504 : TypedTerm cData12396 cData4 :=
  (.fst cData12503)

def cData12505 : TypedTerm cData12396 cData4 :=
  (.star cData12504)

def cData12506 : TypedTerm cData12396 cData4 :=
  (.mul cData12505 cData12504)

def cData12507 : TypedTerm cData12396 cData4 :=
  .one

def cData12508 : TypedFormula cData12396 :=
  (.eq cData12506 cData12507)

def cData12509 : TypedTerm cData12396 cData10 :=
  (.snd cData12503)

def cData12510 : TypedTerm cData12396 cData5 :=
  (.fst cData12509)

def cData12511 : TypedTerm cData12396 cData4 :=
  (.fst cData12510)

def cData12512 : TypedTerm cData12396 cData4 :=
  (.star cData12511)

def cData12513 : TypedTerm cData12396 cData4 :=
  (.mul cData12512 cData12511)

def cData12514 : TypedTerm cData12396 cData4 :=
  (.snd cData12510)

def cData12515 : TypedTerm cData12396 cData4 :=
  (.star cData12514)

def cData12516 : TypedTerm cData12396 cData4 :=
  (.mul cData12515 cData12514)

def cData12517 : TypedTerm cData12396 cData4 :=
  (.add cData12513 cData12516)

def cData12518 : TypedFormula cData12396 :=
  (.eq cData12517 cData12507)

def cData12519 : TypedFormula cData12396 :=
  (.conj cData12508 cData12518)

def cData12520 : TypedFormula cData12396 :=
  (.conj cData12502 cData12519)

def cData12521 : TypedTerm cData12438 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData12522 : TypedTerm cData12438 cData7 :=
  (.fst cData12521)

def cData12523 : List Ty :=
  [cData5, cData5, cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12524 : TypedTerm cData12523 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData12525 : TypedTerm cData12523 cData7 :=
  (.fst cData12524)

def cData12526 : TypedTerm cData12523 cData11 :=
  (.snd cData12524)

def cData12527 : TypedTerm cData12523 cData10 :=
  (.snd cData12526)

def cData12528 : TypedTerm cData12523 cData5 :=
  (.fst cData12527)

def cData12529 : TypedTerm cData12523 cData4 :=
  (.fst cData12528)

def cData12530 : TypedTerm cData12523 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData12531 : TypedTerm cData12523 cData4 :=
  (.fst cData12530)

def cData12532 : TypedTerm cData12523 cData4 :=
  (.star cData12531)

def cData12533 : TypedTerm cData12523 cData4 :=
  (.mul cData12529 cData12532)

def cData12534 : TypedTerm cData12523 cData4 :=
  (.star cData12529)

def cData12535 : TypedTerm cData12523 cData4 :=
  (.mul cData12531 cData12534)

def cData12536 : TypedTerm cData12523 cData4 :=
  (.neg cData12535)

def cData12537 : TypedTerm cData12523 cData4 :=
  (.add cData12533 cData12536)

def cData12538 : TypedTerm cData12523 cData4 :=
  (.snd cData12528)

def cData12539 : TypedTerm cData12523 cData4 :=
  (.snd cData12530)

def cData12540 : TypedTerm cData12523 cData4 :=
  (.star cData12539)

def cData12541 : TypedTerm cData12523 cData4 :=
  (.mul cData12538 cData12540)

def cData12542 : TypedTerm cData12523 cData4 :=
  (.star cData12538)

def cData12543 : TypedTerm cData12523 cData4 :=
  (.mul cData12539 cData12542)

def cData12544 : TypedTerm cData12523 cData4 :=
  (.neg cData12543)

def cData12545 : TypedTerm cData12523 cData4 :=
  (.add cData12541 cData12544)

def cData12546 : TypedTerm cData12523 cData4 :=
  (.add cData12537 cData12545)

def cData12547 : TypedTerm cData12523 cData4 :=
  (.add cData12537 cData12546)

def cData12548 : TypedTerm cData12523 cData5 :=
  (.bound (.succ .zero))

def cData12549 : TypedTerm cData12523 cData4 :=
  (.fst cData12548)

def cData12550 : TypedTerm cData12523 cData4 :=
  (.mul cData12547 cData12549)

def cData12551 : TypedTerm cData12523 cData4 :=
  (.mul cData12529 cData12540)

def cData12552 : TypedTerm cData12523 cData4 :=
  (.mul cData12531 cData12542)

def cData12553 : TypedTerm cData12523 cData4 :=
  (.neg cData12552)

def cData12554 : TypedTerm cData12523 cData4 :=
  (.add cData12551 cData12553)

def cData12555 : TypedTerm cData12523 cData4 :=
  (.snd cData12548)

def cData12556 : TypedTerm cData12523 cData4 :=
  (.mul cData12554 cData12555)

def cData12557 : TypedTerm cData12523 cData4 :=
  (.add cData12550 cData12556)

def cData12558 : TypedTerm cData12523 cData4 :=
  (.mul cData12538 cData12532)

def cData12559 : TypedTerm cData12523 cData4 :=
  (.mul cData12539 cData12534)

def cData12560 : TypedTerm cData12523 cData4 :=
  (.neg cData12559)

def cData12561 : TypedTerm cData12523 cData4 :=
  (.add cData12558 cData12560)

def cData12562 : TypedTerm cData12523 cData4 :=
  (.mul cData12561 cData12549)

def cData12563 : TypedTerm cData12523 cData4 :=
  (.add cData12545 cData12546)

def cData12564 : TypedTerm cData12523 cData4 :=
  (.mul cData12563 cData12555)

def cData12565 : TypedTerm cData12523 cData4 :=
  (.add cData12562 cData12564)

def cData12566 : TypedTerm cData12523 cData5 :=
  (.pair cData12557 cData12565)

def cData12567 : TypedTerm cData12523 cData6 :=
  (.app cData12525 cData12566)

def cData12568 : TypedTerm cData12523 cData5 :=
  (.bound .zero)

def cData12569 : TypedTerm cData12523 cData4 :=
  (.fst cData12568)

def cData12570 : TypedTerm cData12523 cData4 :=
  (.mul cData12547 cData12569)

def cData12571 : TypedTerm cData12523 cData4 :=
  (.snd cData12568)

def cData12572 : TypedTerm cData12523 cData4 :=
  (.mul cData12554 cData12571)

def cData12573 : TypedTerm cData12523 cData4 :=
  (.add cData12570 cData12572)

def cData12574 : TypedTerm cData12523 cData4 :=
  (.mul cData12561 cData12569)

def cData12575 : TypedTerm cData12523 cData4 :=
  (.mul cData12563 cData12571)

def cData12576 : TypedTerm cData12523 cData4 :=
  (.add cData12574 cData12575)

def cData12577 : TypedTerm cData12523 cData5 :=
  (.pair cData12573 cData12576)

def cData12578 : TypedTerm cData12523 cData4 :=
  (.app cData12567 cData12577)

def cData12579 : TypedTerm cData12477 cData6 :=
  (.lam cData12578)

def cData12580 : TypedTerm cData12438 cData7 :=
  (.lam cData12579)

def cData12581 : TypedFormula cData12438 :=
  (.eq cData12522 cData12580)

def cData12582 : TypedTerm cData12438 cData12 :=
  (.snd cData12521)

def cData12583 : TypedTerm cData12438 cData7 :=
  (.fst cData12582)

def cData12584 : TypedFormula cData12438 :=
  (.eq cData12583 cData12522)

def cData12585 : TypedTerm cData12438 cData11 :=
  (.snd cData12582)

def cData12586 : TypedTerm cData12438 cData4 :=
  (.fst cData12585)

def cData12587 : TypedFormula cData12438 :=
  (.eq cData12586 cData12459)

def cData12588 : TypedTerm cData12438 cData10 :=
  (.snd cData12585)

def cData12589 : TypedTerm cData12438 cData5 :=
  (.fst cData12588)

def cData12590 : TypedTerm cData12438 cData4 :=
  (.star cData12446)

def cData12591 : TypedTerm cData12438 cData4 :=
  (.mul cData12443 cData12590)

def cData12592 : TypedTerm cData12438 cData4 :=
  (.mul cData12446 cData12444)

def cData12593 : TypedTerm cData12438 cData4 :=
  (.neg cData12592)

def cData12594 : TypedTerm cData12438 cData4 :=
  (.add cData12591 cData12593)

def cData12595 : TypedTerm cData12438 cData4 :=
  (.star cData12450)

def cData12596 : TypedTerm cData12438 cData4 :=
  (.mul cData12448 cData12595)

def cData12597 : TypedTerm cData12438 cData4 :=
  (.mul cData12450 cData12449)

def cData12598 : TypedTerm cData12438 cData4 :=
  (.neg cData12597)

def cData12599 : TypedTerm cData12438 cData4 :=
  (.add cData12596 cData12598)

def cData12600 : TypedTerm cData12438 cData4 :=
  (.add cData12594 cData12599)

def cData12601 : TypedTerm cData12438 cData4 :=
  (.add cData12594 cData12600)

def cData12602 : TypedTerm cData12438 cData4 :=
  (.mul cData12601 cData12443)

def cData12603 : TypedTerm cData12438 cData4 :=
  (.mul cData12443 cData12595)

def cData12604 : TypedTerm cData12438 cData4 :=
  (.mul cData12446 cData12449)

def cData12605 : TypedTerm cData12438 cData4 :=
  (.neg cData12604)

def cData12606 : TypedTerm cData12438 cData4 :=
  (.add cData12603 cData12605)

def cData12607 : TypedTerm cData12438 cData4 :=
  (.mul cData12606 cData12448)

def cData12608 : TypedTerm cData12438 cData4 :=
  (.add cData12602 cData12607)

def cData12609 : TypedTerm cData12438 cData4 :=
  (.mul cData12448 cData12590)

def cData12610 : TypedTerm cData12438 cData4 :=
  (.mul cData12450 cData12444)

def cData12611 : TypedTerm cData12438 cData4 :=
  (.neg cData12610)

def cData12612 : TypedTerm cData12438 cData4 :=
  (.add cData12609 cData12611)

def cData12613 : TypedTerm cData12438 cData4 :=
  (.mul cData12612 cData12443)

def cData12614 : TypedTerm cData12438 cData4 :=
  (.add cData12599 cData12600)

def cData12615 : TypedTerm cData12438 cData4 :=
  (.mul cData12614 cData12448)

def cData12616 : TypedTerm cData12438 cData4 :=
  (.add cData12613 cData12615)

def cData12617 : TypedTerm cData12438 cData5 :=
  (.pair cData12608 cData12616)

def cData12618 : TypedFormula cData12438 :=
  (.eq cData12589 cData12617)

def cData12619 : List Ty :=
  [cData8, cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12620 : List Ty :=
  [cData16, cData8, cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12621 : TypedTerm cData12620 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData12622 : TypedTerm cData12620 cData11 :=
  (.snd cData12621)

def cData12623 : TypedTerm cData12620 cData10 :=
  (.snd cData12622)

def cData12624 : TypedTerm cData12620 cData9 :=
  (.snd cData12623)

def cData12625 : TypedTerm cData12620 cData8 :=
  (.bound (.succ .zero))

def cData12626 : TypedTerm cData12620 cData6 :=
  (.app cData12624 cData12625)

def cData12627 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12628 : TypedTerm cData12627 cData16 :=
  (.bound (.succ .zero))

def cData12629 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData105, cData5, cData12, cData105, cData5, cData12, cData2]

def cData12630 : TypedTerm cData12629 cData15 :=
  (.bound .zero)

def cData12631 : TypedTerm cData12629 cData4 :=
  (.fst cData12630)

def cData12632 : TypedTerm cData12629 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData12633 : TypedTerm cData12629 cData4 :=
  .one

def cData12634 : TypedTerm cData12629 cData5 :=
  (.bound (.succ .zero))

def cData12635 : TypedTerm cData12629 cData4 :=
  (.fst cData12634)

def cData12636 : TypedTerm cData12629 cData5 :=
  (.snd cData12630)

def cData12637 : TypedTerm cData12629 cData4 :=
  (.fst cData12636)

def cData12638 : TypedTerm cData12629 cData4 :=
  (.star cData12637)

def cData12639 : TypedTerm cData12629 cData4 :=
  (.mul cData12635 cData12638)

def cData12640 : TypedTerm cData12629 cData4 :=
  (.snd cData12634)

def cData12641 : TypedTerm cData12629 cData4 :=
  (.snd cData12636)

def cData12642 : TypedTerm cData12629 cData4 :=
  (.star cData12641)

def cData12643 : TypedTerm cData12629 cData4 :=
  (.mul cData12640 cData12642)

def cData12644 : TypedTerm cData12629 cData4 :=
  (.add cData12639 cData12643)

def cData12645 : TypedTerm cData12629 cData4 :=
  (.add cData12633 cData12644)

def cData12646 : TypedTerm cData12629 cData4 :=
  (.mul cData12645 cData12645)

def cData12647 : TypedTerm cData12629 cData4 :=
  (.mul cData12646 cData12645)

def cData12648 : TypedTerm cData12629 cData4 :=
  (.neg cData12644)

def cData12649 : TypedTerm cData12629 cData4 :=
  (.add cData12633 cData12648)

def cData12650 : TypedTerm cData12629 cData4 :=
  (.mul cData12649 cData12649)

def cData12651 : TypedTerm cData12629 cData4 :=
  (.mul cData12650 cData12649)

def cData12652 : TypedTerm cData12629 cData4 :=
  (.inv cData12651)

def cData12653 : TypedTerm cData12629 cData4 :=
  (.ite cData12632 cData12647 cData12652)

def cData12654 : TypedTerm cData12629 cData4 :=
  (.mul cData12631 cData12653)

def cData12655 : TypedTerm cData12627 cData4 :=
  (.sum cData12628 cData12654)

def cData12656 : TypedTerm cData12620 cData6 :=
  (.lam cData12655)

def cData12657 : TypedFormula cData12620 :=
  (.eq cData12626 cData12656)

def cData12658 : TypedTerm cData12620 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData12659 : TypedTerm cData12620 cData12 :=
  (.snd cData12658)

def cData12660 : TypedTerm cData12620 cData11 :=
  (.snd cData12659)

def cData12661 : TypedTerm cData12620 cData10 :=
  (.snd cData12660)

def cData12662 : TypedTerm cData12620 cData9 :=
  (.snd cData12661)

def cData12663 : TypedTerm cData12620 cData6 :=
  (.app cData12662 cData12625)

def cData12664 : TypedTerm cData12629 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData12665 : TypedTerm cData12629 cData11 :=
  (.snd cData12664)

def cData12666 : TypedTerm cData12629 cData10 :=
  (.snd cData12665)

def cData12667 : TypedTerm cData12629 cData5 :=
  (.fst cData12666)

def cData12668 : TypedTerm cData12629 cData4 :=
  (.fst cData12667)

def cData12669 : TypedTerm cData12629 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData12670 : TypedTerm cData12629 cData4 :=
  (.fst cData12669)

def cData12671 : TypedTerm cData12629 cData4 :=
  (.star cData12670)

def cData12672 : TypedTerm cData12629 cData4 :=
  (.mul cData12668 cData12671)

def cData12673 : TypedTerm cData12629 cData4 :=
  (.star cData12668)

def cData12674 : TypedTerm cData12629 cData4 :=
  (.mul cData12670 cData12673)

def cData12675 : TypedTerm cData12629 cData4 :=
  (.neg cData12674)

def cData12676 : TypedTerm cData12629 cData4 :=
  (.add cData12672 cData12675)

def cData12677 : TypedTerm cData12629 cData4 :=
  (.snd cData12667)

def cData12678 : TypedTerm cData12629 cData4 :=
  (.snd cData12669)

def cData12679 : TypedTerm cData12629 cData4 :=
  (.star cData12678)

def cData12680 : TypedTerm cData12629 cData4 :=
  (.mul cData12677 cData12679)

def cData12681 : TypedTerm cData12629 cData4 :=
  (.star cData12677)

def cData12682 : TypedTerm cData12629 cData4 :=
  (.mul cData12678 cData12681)

def cData12683 : TypedTerm cData12629 cData4 :=
  (.neg cData12682)

def cData12684 : TypedTerm cData12629 cData4 :=
  (.add cData12680 cData12683)

def cData12685 : TypedTerm cData12629 cData4 :=
  (.add cData12676 cData12684)

def cData12686 : TypedTerm cData12629 cData4 :=
  (.add cData12676 cData12685)

def cData12687 : TypedTerm cData12629 cData4 :=
  (.mul cData12686 cData12637)

def cData12688 : TypedTerm cData12629 cData4 :=
  (.mul cData12668 cData12679)

def cData12689 : TypedTerm cData12629 cData4 :=
  (.mul cData12670 cData12681)

def cData12690 : TypedTerm cData12629 cData4 :=
  (.neg cData12689)

def cData12691 : TypedTerm cData12629 cData4 :=
  (.add cData12688 cData12690)

def cData12692 : TypedTerm cData12629 cData4 :=
  (.mul cData12691 cData12641)

def cData12693 : TypedTerm cData12629 cData4 :=
  (.add cData12687 cData12692)

def cData12694 : TypedTerm cData12629 cData4 :=
  (.mul cData12677 cData12671)

def cData12695 : TypedTerm cData12629 cData4 :=
  (.mul cData12678 cData12673)

def cData12696 : TypedTerm cData12629 cData4 :=
  (.neg cData12695)

def cData12697 : TypedTerm cData12629 cData4 :=
  (.add cData12694 cData12696)

def cData12698 : TypedTerm cData12629 cData4 :=
  (.mul cData12697 cData12637)

def cData12699 : TypedTerm cData12629 cData4 :=
  (.add cData12684 cData12685)

def cData12700 : TypedTerm cData12629 cData4 :=
  (.mul cData12699 cData12641)

def cData12701 : TypedTerm cData12629 cData4 :=
  (.add cData12698 cData12700)

def cData12702 : TypedTerm cData12629 cData5 :=
  (.pair cData12693 cData12701)

def cData12703 : TypedTerm cData12629 cData4 :=
  (.fst cData12702)

def cData12704 : TypedTerm cData12629 cData4 :=
  (.star cData12703)

def cData12705 : TypedTerm cData12629 cData4 :=
  (.mul cData12635 cData12704)

def cData12706 : TypedTerm cData12629 cData4 :=
  (.snd cData12702)

def cData12707 : TypedTerm cData12629 cData4 :=
  (.star cData12706)

def cData12708 : TypedTerm cData12629 cData4 :=
  (.mul cData12640 cData12707)

def cData12709 : TypedTerm cData12629 cData4 :=
  (.add cData12705 cData12708)

def cData12710 : TypedTerm cData12629 cData4 :=
  (.add cData12633 cData12709)

def cData12711 : TypedTerm cData12629 cData4 :=
  (.mul cData12710 cData12710)

def cData12712 : TypedTerm cData12629 cData4 :=
  (.mul cData12711 cData12710)

def cData12713 : TypedTerm cData12629 cData4 :=
  (.neg cData12709)

def cData12714 : TypedTerm cData12629 cData4 :=
  (.add cData12633 cData12713)

def cData12715 : TypedTerm cData12629 cData4 :=
  (.mul cData12714 cData12714)

def cData12716 : TypedTerm cData12629 cData4 :=
  (.mul cData12715 cData12714)

def cData12717 : TypedTerm cData12629 cData4 :=
  (.inv cData12716)

def cData12718 : TypedTerm cData12629 cData4 :=
  (.ite cData12632 cData12712 cData12717)

def cData12719 : TypedTerm cData12629 cData4 :=
  (.mul cData12631 cData12718)

def cData12720 : TypedTerm cData12627 cData4 :=
  (.sum cData12628 cData12719)

def cData12721 : TypedTerm cData12620 cData6 :=
  (.lam cData12720)

def cData12722 : TypedFormula cData12620 :=
  (.eq cData12663 cData12721)

def cData12723 : TypedFormula cData12620 :=
  (.imp cData12657 cData12722)

def cData12724 : TypedFormula cData12619 :=
  (.all cData16 cData12723)

def cData12725 : TypedFormula cData12438 :=
  (.all cData8 cData12724)

def cData12726 : TypedFormula cData12438 :=
  (.conj cData12618 cData12725)

def cData12727 : TypedFormula cData12438 :=
  (.conj cData12587 cData12726)

def cData12728 : TypedFormula cData12438 :=
  (.conj cData12584 cData12727)

def cData12729 : TypedFormula cData12438 :=
  (.conj cData12581 cData12728)

def cData12730 : TypedFormula cData12438 :=
  (.conj cData12461 cData12729)

def cData12731 : TypedFormula cData12396 :=
  (.ex cData5 cData12730)

def cData12732 : TypedFormula cData12396 :=
  (.conj cData12520 cData12731)

def cData12733 : TypedFormula cData12396 :=
  (.conj cData12474 cData12732)

def cData12734 : TypedTerm cData12398 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData12735 : TypedTerm cData12398 cData12 :=
  (.snd cData12734)

def cData12736 : TypedTerm cData12398 cData11 :=
  (.snd cData12735)

def cData12737 : TypedTerm cData12398 cData10 :=
  (.snd cData12736)

def cData12738 : TypedTerm cData12398 cData9 :=
  (.snd cData12737)

def cData12739 : TypedTerm cData12398 cData6 :=
  (.app cData12738 cData12403)

def cData12740 : TypedFormula cData12398 :=
  (.eq cData12739 cData12434)

def cData12741 : TypedFormula cData12397 :=
  (.ex cData16 cData12740)

def cData12742 : TypedFormula cData12396 :=
  (.all cData8 cData12741)

def cData12743 : TypedTerm cData12438 cData105 :=
  (.bound (.succ .zero))

def cData12744 : TypedTerm cData12438 cData7 :=
  (.fst cData12743)

def cData12745 : TypedFormula cData12438 :=
  (.eq cData12744 cData12580)

def cData12746 : TypedTerm cData12438 cData12 :=
  (.snd cData12743)

def cData12747 : TypedTerm cData12438 cData7 :=
  (.fst cData12746)

def cData12748 : TypedFormula cData12438 :=
  (.eq cData12747 cData12744)

def cData12749 : TypedTerm cData12438 cData11 :=
  (.snd cData12746)

def cData12750 : TypedTerm cData12438 cData4 :=
  (.fst cData12749)

def cData12751 : TypedFormula cData12438 :=
  (.eq cData12750 cData12459)

def cData12752 : TypedTerm cData12438 cData10 :=
  (.snd cData12749)

def cData12753 : TypedTerm cData12438 cData5 :=
  (.fst cData12752)

def cData12754 : TypedFormula cData12438 :=
  (.eq cData12753 cData12617)

def cData12755 : TypedTerm cData12620 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12756 : TypedTerm cData12620 cData12 :=
  (.snd cData12755)

def cData12757 : TypedTerm cData12620 cData11 :=
  (.snd cData12756)

def cData12758 : TypedTerm cData12620 cData10 :=
  (.snd cData12757)

def cData12759 : TypedTerm cData12620 cData9 :=
  (.snd cData12758)

def cData12760 : TypedTerm cData12620 cData6 :=
  (.app cData12759 cData12625)

def cData12761 : TypedFormula cData12620 :=
  (.eq cData12760 cData12721)

def cData12762 : TypedFormula cData12620 :=
  (.imp cData12657 cData12761)

def cData12763 : TypedFormula cData12619 :=
  (.all cData16 cData12762)

def cData12764 : TypedFormula cData12438 :=
  (.all cData8 cData12763)

def cData12765 : TypedFormula cData12438 :=
  (.conj cData12754 cData12764)

def cData12766 : TypedFormula cData12438 :=
  (.conj cData12751 cData12765)

def cData12767 : TypedFormula cData12438 :=
  (.conj cData12748 cData12766)

def cData12768 : TypedFormula cData12438 :=
  (.conj cData12745 cData12767)

def cData12769 : TypedFormula cData12438 :=
  (.conj cData12461 cData12768)

def cData12770 : TypedFormula cData12396 :=
  (.ex cData5 cData12769)

def cData12771 : TypedFormula cData12396 :=
  (.conj cData12520 cData12770)

def cData12772 : TypedFormula cData12396 :=
  (.conj cData12742 cData12771)

def cData12773 : TypedTerm cData12396 cData105 :=
  (.bound (.succ .zero))

def cData12774 : TypedTerm cData12396 cData105 :=
  (.bound .zero)

def cData12775 : TypedFormula cData12396 :=
  (.eq cData12773 cData12774)

def cData12776 : TypedFormula cData12396 :=
  (.imp cData12772 cData12775)

def cData12777 : TypedFormula cData12396 :=
  (.imp cData12733 cData12776)

def cData12778 : TypedFormula cData12396 :=
  (.imp cData12465 cData12777)

def cData12779 : TypedFormula cData12396 :=
  (.imp cData12437 cData12778)

def cData12780 : TypedFormula cData12395 :=
  (.all cData105 cData12779)

def cData12781 : TypedFormula cData12394 :=
  (.all cData105 cData12780)

def cData12782 : TypedFormula cData12393 :=
  (.all cData5 cData12781)

def cData12783 : TypedFormula cData1330 :=
  (.all cData12 cData12782)

def cData12784 : List Ty :=
  [cData2, cData105, cData5, cData12, cData2]

def cData12785 : List Ty :=
  [cData12, cData2, cData105, cData5, cData12, cData2]

def cData12786 : List Ty :=
  [cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12787 : List Ty :=
  [cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12788 : List Ty :=
  [cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12789 : List Ty :=
  [cData8, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12790 : List Ty :=
  [cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12791 : TypedTerm cData12790 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData12792 : TypedTerm cData12790 cData11 :=
  (.snd cData12791)

def cData12793 : TypedTerm cData12790 cData10 :=
  (.snd cData12792)

def cData12794 : TypedTerm cData12790 cData9 :=
  (.snd cData12793)

def cData12795 : TypedTerm cData12790 cData8 :=
  (.bound (.succ .zero))

def cData12796 : TypedTerm cData12790 cData6 :=
  (.app cData12794 cData12795)

def cData12797 : List Ty :=
  [cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12798 : TypedTerm cData12797 cData16 :=
  (.bound (.succ .zero))

def cData12799 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12800 : TypedTerm cData12799 cData15 :=
  (.bound .zero)

def cData12801 : TypedTerm cData12799 cData4 :=
  (.fst cData12800)

def cData12802 : TypedTerm cData12799 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData12803 : TypedTerm cData12799 cData4 :=
  .one

def cData12804 : TypedTerm cData12799 cData5 :=
  (.bound (.succ .zero))

def cData12805 : TypedTerm cData12799 cData4 :=
  (.fst cData12804)

def cData12806 : TypedTerm cData12799 cData5 :=
  (.snd cData12800)

def cData12807 : TypedTerm cData12799 cData4 :=
  (.fst cData12806)

def cData12808 : TypedTerm cData12799 cData4 :=
  (.star cData12807)

def cData12809 : TypedTerm cData12799 cData4 :=
  (.mul cData12805 cData12808)

def cData12810 : TypedTerm cData12799 cData4 :=
  (.snd cData12804)

def cData12811 : TypedTerm cData12799 cData4 :=
  (.snd cData12806)

def cData12812 : TypedTerm cData12799 cData4 :=
  (.star cData12811)

def cData12813 : TypedTerm cData12799 cData4 :=
  (.mul cData12810 cData12812)

def cData12814 : TypedTerm cData12799 cData4 :=
  (.add cData12809 cData12813)

def cData12815 : TypedTerm cData12799 cData4 :=
  (.add cData12803 cData12814)

def cData12816 : TypedTerm cData12799 cData4 :=
  (.mul cData12815 cData12815)

def cData12817 : TypedTerm cData12799 cData4 :=
  (.mul cData12816 cData12815)

def cData12818 : TypedTerm cData12799 cData4 :=
  (.neg cData12814)

def cData12819 : TypedTerm cData12799 cData4 :=
  (.add cData12803 cData12818)

def cData12820 : TypedTerm cData12799 cData4 :=
  (.mul cData12819 cData12819)

def cData12821 : TypedTerm cData12799 cData4 :=
  (.mul cData12820 cData12819)

def cData12822 : TypedTerm cData12799 cData4 :=
  (.inv cData12821)

def cData12823 : TypedTerm cData12799 cData4 :=
  (.ite cData12802 cData12817 cData12822)

def cData12824 : TypedTerm cData12799 cData4 :=
  (.mul cData12801 cData12823)

def cData12825 : TypedTerm cData12797 cData4 :=
  (.sum cData12798 cData12824)

def cData12826 : TypedTerm cData12790 cData6 :=
  (.lam cData12825)

def cData12827 : TypedFormula cData12790 :=
  (.eq cData12796 cData12826)

def cData12828 : TypedFormula cData12789 :=
  (.ex cData16 cData12827)

def cData12829 : TypedFormula cData12788 :=
  (.all cData8 cData12828)

def cData12830 : List Ty :=
  [cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12831 : TypedTerm cData12830 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData12832 : TypedTerm cData12830 cData11 :=
  (.snd cData12831)

def cData12833 : TypedTerm cData12830 cData10 :=
  (.snd cData12832)

def cData12834 : TypedTerm cData12830 cData5 :=
  (.fst cData12833)

def cData12835 : TypedTerm cData12830 cData4 :=
  (.fst cData12834)

def cData12836 : TypedTerm cData12830 cData4 :=
  (.star cData12835)

def cData12837 : TypedTerm cData12830 cData5 :=
  (.bound .zero)

def cData12838 : TypedTerm cData12830 cData4 :=
  (.fst cData12837)

def cData12839 : TypedTerm cData12830 cData4 :=
  (.mul cData12836 cData12838)

def cData12840 : TypedTerm cData12830 cData4 :=
  (.snd cData12834)

def cData12841 : TypedTerm cData12830 cData4 :=
  (.star cData12840)

def cData12842 : TypedTerm cData12830 cData4 :=
  (.snd cData12837)

def cData12843 : TypedTerm cData12830 cData4 :=
  (.mul cData12841 cData12842)

def cData12844 : TypedTerm cData12830 cData4 :=
  (.add cData12839 cData12843)

def cData12845 : TypedTerm cData12830 cData4 :=
  .zero

def cData12846 : TypedFormula cData12830 :=
  (.eq cData12844 cData12845)

def cData12847 : TypedTerm cData12830 cData4 :=
  (.mul cData12835 cData12842)

def cData12848 : TypedTerm cData12830 cData4 :=
  (.mul cData12840 cData12838)

def cData12849 : TypedTerm cData12830 cData4 :=
  (.neg cData12848)

def cData12850 : TypedTerm cData12830 cData4 :=
  (.add cData12847 cData12849)

def cData12851 : TypedTerm cData12830 cData4 :=
  (.fst cData12832)

def cData12852 : TypedFormula cData12830 :=
  (.eq cData12850 cData12851)

def cData12853 : TypedFormula cData12830 :=
  (.conj cData12846 cData12852)

def cData12854 : TypedTerm cData12830 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12855 : TypedFormula cData12830 :=
  (.eq cData12837 cData12854)

def cData12856 : TypedFormula cData12830 :=
  (.imp cData12853 cData12855)

def cData12857 : TypedFormula cData12788 :=
  (.all cData5 cData12856)

def cData12858 : TypedTerm cData12790 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12859 : TypedTerm cData12790 cData12 :=
  (.snd cData12858)

def cData12860 : TypedTerm cData12790 cData11 :=
  (.snd cData12859)

def cData12861 : TypedTerm cData12790 cData10 :=
  (.snd cData12860)

def cData12862 : TypedTerm cData12790 cData9 :=
  (.snd cData12861)

def cData12863 : TypedTerm cData12790 cData6 :=
  (.app cData12862 cData12795)

def cData12864 : TypedFormula cData12790 :=
  (.eq cData12863 cData12826)

def cData12865 : TypedFormula cData12789 :=
  (.ex cData16 cData12864)

def cData12866 : TypedFormula cData12788 :=
  (.all cData8 cData12865)

def cData12867 : TypedTerm cData12788 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData12868 : TypedTerm cData12788 cData7 :=
  (.fst cData12867)

def cData12869 : List Ty :=
  [cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12870 : TypedTerm cData12869 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData12871 : TypedTerm cData12869 cData4 :=
  .one

def cData12872 : TypedTerm cData12869 cData5 :=
  (.bound (.succ .zero))

def cData12873 : TypedTerm cData12869 cData4 :=
  (.fst cData12872)

def cData12874 : TypedTerm cData12869 cData5 :=
  (.bound .zero)

def cData12875 : TypedTerm cData12869 cData4 :=
  (.fst cData12874)

def cData12876 : TypedTerm cData12869 cData4 :=
  (.star cData12875)

def cData12877 : TypedTerm cData12869 cData4 :=
  (.mul cData12873 cData12876)

def cData12878 : TypedTerm cData12869 cData4 :=
  (.snd cData12872)

def cData12879 : TypedTerm cData12869 cData4 :=
  (.snd cData12874)

def cData12880 : TypedTerm cData12869 cData4 :=
  (.star cData12879)

def cData12881 : TypedTerm cData12869 cData4 :=
  (.mul cData12878 cData12880)

def cData12882 : TypedTerm cData12869 cData4 :=
  (.add cData12877 cData12881)

def cData12883 : TypedTerm cData12869 cData4 :=
  (.add cData12871 cData12882)

def cData12884 : TypedTerm cData12869 cData4 :=
  (.mul cData12883 cData12883)

def cData12885 : TypedTerm cData12869 cData4 :=
  (.mul cData12884 cData12883)

def cData12886 : TypedTerm cData12869 cData4 :=
  (.neg cData12882)

def cData12887 : TypedTerm cData12869 cData4 :=
  (.add cData12871 cData12886)

def cData12888 : TypedTerm cData12869 cData4 :=
  (.mul cData12887 cData12887)

def cData12889 : TypedTerm cData12869 cData4 :=
  (.mul cData12888 cData12887)

def cData12890 : TypedTerm cData12869 cData4 :=
  (.inv cData12889)

def cData12891 : TypedTerm cData12869 cData4 :=
  (.ite cData12870 cData12885 cData12890)

def cData12892 : TypedTerm cData12830 cData6 :=
  (.lam cData12891)

def cData12893 : TypedTerm cData12788 cData7 :=
  (.lam cData12892)

def cData12894 : TypedFormula cData12788 :=
  (.eq cData12868 cData12893)

def cData12895 : TypedTerm cData12788 cData11 :=
  (.snd cData12867)

def cData12896 : TypedTerm cData12788 cData4 :=
  (.fst cData12895)

def cData12897 : TypedTerm cData12788 cData4 :=
  (.star cData12896)

def cData12898 : TypedTerm cData12788 cData4 :=
  (.mul cData12897 cData12896)

def cData12899 : TypedTerm cData12788 cData4 :=
  .one

def cData12900 : TypedFormula cData12788 :=
  (.eq cData12898 cData12899)

def cData12901 : TypedTerm cData12788 cData10 :=
  (.snd cData12895)

def cData12902 : TypedTerm cData12788 cData5 :=
  (.fst cData12901)

def cData12903 : TypedTerm cData12788 cData4 :=
  (.fst cData12902)

def cData12904 : TypedTerm cData12788 cData4 :=
  (.star cData12903)

def cData12905 : TypedTerm cData12788 cData4 :=
  (.mul cData12904 cData12903)

def cData12906 : TypedTerm cData12788 cData4 :=
  (.snd cData12902)

def cData12907 : TypedTerm cData12788 cData4 :=
  (.star cData12906)

def cData12908 : TypedTerm cData12788 cData4 :=
  (.mul cData12907 cData12906)

def cData12909 : TypedTerm cData12788 cData4 :=
  (.add cData12905 cData12908)

def cData12910 : TypedFormula cData12788 :=
  (.eq cData12909 cData12899)

def cData12911 : TypedFormula cData12788 :=
  (.conj cData12900 cData12910)

def cData12912 : TypedFormula cData12788 :=
  (.conj cData12894 cData12911)

def cData12913 : TypedTerm cData12830 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData12914 : TypedTerm cData12830 cData7 :=
  (.fst cData12913)

def cData12915 : List Ty :=
  [cData5, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData12916 : TypedTerm cData12915 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData12917 : TypedTerm cData12915 cData7 :=
  (.fst cData12916)

def cData12918 : TypedTerm cData12915 cData11 :=
  (.snd cData12916)

def cData12919 : TypedTerm cData12915 cData10 :=
  (.snd cData12918)

def cData12920 : TypedTerm cData12915 cData5 :=
  (.fst cData12919)

def cData12921 : TypedTerm cData12915 cData4 :=
  (.fst cData12920)

def cData12922 : TypedTerm cData12915 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData12923 : TypedTerm cData12915 cData4 :=
  (.fst cData12922)

def cData12924 : TypedTerm cData12915 cData4 :=
  (.star cData12923)

def cData12925 : TypedTerm cData12915 cData4 :=
  (.mul cData12921 cData12924)

def cData12926 : TypedTerm cData12915 cData4 :=
  (.star cData12921)

def cData12927 : TypedTerm cData12915 cData4 :=
  (.mul cData12923 cData12926)

def cData12928 : TypedTerm cData12915 cData4 :=
  (.neg cData12927)

def cData12929 : TypedTerm cData12915 cData4 :=
  (.add cData12925 cData12928)

def cData12930 : TypedTerm cData12915 cData4 :=
  (.snd cData12920)

def cData12931 : TypedTerm cData12915 cData4 :=
  (.snd cData12922)

def cData12932 : TypedTerm cData12915 cData4 :=
  (.star cData12931)

def cData12933 : TypedTerm cData12915 cData4 :=
  (.mul cData12930 cData12932)

def cData12934 : TypedTerm cData12915 cData4 :=
  (.star cData12930)

def cData12935 : TypedTerm cData12915 cData4 :=
  (.mul cData12931 cData12934)

def cData12936 : TypedTerm cData12915 cData4 :=
  (.neg cData12935)

def cData12937 : TypedTerm cData12915 cData4 :=
  (.add cData12933 cData12936)

def cData12938 : TypedTerm cData12915 cData4 :=
  (.add cData12929 cData12937)

def cData12939 : TypedTerm cData12915 cData4 :=
  (.add cData12929 cData12938)

def cData12940 : TypedTerm cData12915 cData5 :=
  (.bound (.succ .zero))

def cData12941 : TypedTerm cData12915 cData4 :=
  (.fst cData12940)

def cData12942 : TypedTerm cData12915 cData4 :=
  (.mul cData12939 cData12941)

def cData12943 : TypedTerm cData12915 cData4 :=
  (.mul cData12921 cData12932)

def cData12944 : TypedTerm cData12915 cData4 :=
  (.mul cData12923 cData12934)

def cData12945 : TypedTerm cData12915 cData4 :=
  (.neg cData12944)

def cData12946 : TypedTerm cData12915 cData4 :=
  (.add cData12943 cData12945)

def cData12947 : TypedTerm cData12915 cData4 :=
  (.snd cData12940)

def cData12948 : TypedTerm cData12915 cData4 :=
  (.mul cData12946 cData12947)

def cData12949 : TypedTerm cData12915 cData4 :=
  (.add cData12942 cData12948)

def cData12950 : TypedTerm cData12915 cData4 :=
  (.mul cData12930 cData12924)

def cData12951 : TypedTerm cData12915 cData4 :=
  (.mul cData12931 cData12926)

def cData12952 : TypedTerm cData12915 cData4 :=
  (.neg cData12951)

def cData12953 : TypedTerm cData12915 cData4 :=
  (.add cData12950 cData12952)

def cData12954 : TypedTerm cData12915 cData4 :=
  (.mul cData12953 cData12941)

def cData12955 : TypedTerm cData12915 cData4 :=
  (.add cData12937 cData12938)

def cData12956 : TypedTerm cData12915 cData4 :=
  (.mul cData12955 cData12947)

def cData12957 : TypedTerm cData12915 cData4 :=
  (.add cData12954 cData12956)

def cData12958 : TypedTerm cData12915 cData5 :=
  (.pair cData12949 cData12957)

def cData12959 : TypedTerm cData12915 cData6 :=
  (.app cData12917 cData12958)

def cData12960 : TypedTerm cData12915 cData5 :=
  (.bound .zero)

def cData12961 : TypedTerm cData12915 cData4 :=
  (.fst cData12960)

def cData12962 : TypedTerm cData12915 cData4 :=
  (.mul cData12939 cData12961)

def cData12963 : TypedTerm cData12915 cData4 :=
  (.snd cData12960)

def cData12964 : TypedTerm cData12915 cData4 :=
  (.mul cData12946 cData12963)

def cData12965 : TypedTerm cData12915 cData4 :=
  (.add cData12962 cData12964)

def cData12966 : TypedTerm cData12915 cData4 :=
  (.mul cData12953 cData12961)

def cData12967 : TypedTerm cData12915 cData4 :=
  (.mul cData12955 cData12963)

def cData12968 : TypedTerm cData12915 cData4 :=
  (.add cData12966 cData12967)

def cData12969 : TypedTerm cData12915 cData5 :=
  (.pair cData12965 cData12968)

def cData12970 : TypedTerm cData12915 cData4 :=
  (.app cData12959 cData12969)

def cData12971 : TypedTerm cData12869 cData6 :=
  (.lam cData12970)

def cData12972 : TypedTerm cData12830 cData7 :=
  (.lam cData12971)

def cData12973 : TypedFormula cData12830 :=
  (.eq cData12914 cData12972)

def cData12974 : TypedTerm cData12830 cData12 :=
  (.snd cData12913)

def cData12975 : TypedTerm cData12830 cData7 :=
  (.fst cData12974)

def cData12976 : TypedFormula cData12830 :=
  (.eq cData12975 cData12914)

def cData12977 : TypedTerm cData12830 cData11 :=
  (.snd cData12974)

def cData12978 : TypedTerm cData12830 cData4 :=
  (.fst cData12977)

def cData12979 : TypedFormula cData12830 :=
  (.eq cData12978 cData12851)

def cData12980 : TypedTerm cData12830 cData10 :=
  (.snd cData12977)

def cData12981 : TypedTerm cData12830 cData5 :=
  (.fst cData12980)

def cData12982 : TypedTerm cData12830 cData4 :=
  (.star cData12838)

def cData12983 : TypedTerm cData12830 cData4 :=
  (.mul cData12835 cData12982)

def cData12984 : TypedTerm cData12830 cData4 :=
  (.mul cData12838 cData12836)

def cData12985 : TypedTerm cData12830 cData4 :=
  (.neg cData12984)

def cData12986 : TypedTerm cData12830 cData4 :=
  (.add cData12983 cData12985)

def cData12987 : TypedTerm cData12830 cData4 :=
  (.star cData12842)

def cData12988 : TypedTerm cData12830 cData4 :=
  (.mul cData12840 cData12987)

def cData12989 : TypedTerm cData12830 cData4 :=
  (.mul cData12842 cData12841)

def cData12990 : TypedTerm cData12830 cData4 :=
  (.neg cData12989)

def cData12991 : TypedTerm cData12830 cData4 :=
  (.add cData12988 cData12990)

def cData12992 : TypedTerm cData12830 cData4 :=
  (.add cData12986 cData12991)

def cData12993 : TypedTerm cData12830 cData4 :=
  (.add cData12986 cData12992)

def cData12994 : TypedTerm cData12830 cData4 :=
  (.mul cData12993 cData12835)

def cData12995 : TypedTerm cData12830 cData4 :=
  (.mul cData12835 cData12987)

def cData12996 : TypedTerm cData12830 cData4 :=
  (.mul cData12838 cData12841)

def cData12997 : TypedTerm cData12830 cData4 :=
  (.neg cData12996)

def cData12998 : TypedTerm cData12830 cData4 :=
  (.add cData12995 cData12997)

def cData12999 : TypedTerm cData12830 cData4 :=
  (.mul cData12998 cData12840)

def cData13000 : TypedTerm cData12830 cData4 :=
  (.add cData12994 cData12999)

def cData13001 : TypedTerm cData12830 cData4 :=
  (.mul cData12840 cData12982)

def cData13002 : TypedTerm cData12830 cData4 :=
  (.mul cData12842 cData12836)

def cData13003 : TypedTerm cData12830 cData4 :=
  (.neg cData13002)

def cData13004 : TypedTerm cData12830 cData4 :=
  (.add cData13001 cData13003)

def cData13005 : TypedTerm cData12830 cData4 :=
  (.mul cData13004 cData12835)

def cData13006 : TypedTerm cData12830 cData4 :=
  (.add cData12991 cData12992)

def cData13007 : TypedTerm cData12830 cData4 :=
  (.mul cData13006 cData12840)

def cData13008 : TypedTerm cData12830 cData4 :=
  (.add cData13005 cData13007)

def cData13009 : TypedTerm cData12830 cData5 :=
  (.pair cData13000 cData13008)

def cData13010 : TypedFormula cData12830 :=
  (.eq cData12981 cData13009)

def cData13011 : List Ty :=
  [cData8, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13012 : List Ty :=
  [cData16, cData8, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13013 : TypedTerm cData13012 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData13014 : TypedTerm cData13012 cData11 :=
  (.snd cData13013)

def cData13015 : TypedTerm cData13012 cData10 :=
  (.snd cData13014)

def cData13016 : TypedTerm cData13012 cData9 :=
  (.snd cData13015)

def cData13017 : TypedTerm cData13012 cData8 :=
  (.bound (.succ .zero))

def cData13018 : TypedTerm cData13012 cData6 :=
  (.app cData13016 cData13017)

def cData13019 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13020 : TypedTerm cData13019 cData16 :=
  (.bound (.succ .zero))

def cData13021 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13022 : TypedTerm cData13021 cData15 :=
  (.bound .zero)

def cData13023 : TypedTerm cData13021 cData4 :=
  (.fst cData13022)

def cData13024 : TypedTerm cData13021 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData13025 : TypedTerm cData13021 cData4 :=
  .one

def cData13026 : TypedTerm cData13021 cData5 :=
  (.bound (.succ .zero))

def cData13027 : TypedTerm cData13021 cData4 :=
  (.fst cData13026)

def cData13028 : TypedTerm cData13021 cData5 :=
  (.snd cData13022)

def cData13029 : TypedTerm cData13021 cData4 :=
  (.fst cData13028)

def cData13030 : TypedTerm cData13021 cData4 :=
  (.star cData13029)

def cData13031 : TypedTerm cData13021 cData4 :=
  (.mul cData13027 cData13030)

def cData13032 : TypedTerm cData13021 cData4 :=
  (.snd cData13026)

def cData13033 : TypedTerm cData13021 cData4 :=
  (.snd cData13028)

def cData13034 : TypedTerm cData13021 cData4 :=
  (.star cData13033)

def cData13035 : TypedTerm cData13021 cData4 :=
  (.mul cData13032 cData13034)

def cData13036 : TypedTerm cData13021 cData4 :=
  (.add cData13031 cData13035)

def cData13037 : TypedTerm cData13021 cData4 :=
  (.add cData13025 cData13036)

def cData13038 : TypedTerm cData13021 cData4 :=
  (.mul cData13037 cData13037)

def cData13039 : TypedTerm cData13021 cData4 :=
  (.mul cData13038 cData13037)

def cData13040 : TypedTerm cData13021 cData4 :=
  (.neg cData13036)

def cData13041 : TypedTerm cData13021 cData4 :=
  (.add cData13025 cData13040)

def cData13042 : TypedTerm cData13021 cData4 :=
  (.mul cData13041 cData13041)

def cData13043 : TypedTerm cData13021 cData4 :=
  (.mul cData13042 cData13041)

def cData13044 : TypedTerm cData13021 cData4 :=
  (.inv cData13043)

def cData13045 : TypedTerm cData13021 cData4 :=
  (.ite cData13024 cData13039 cData13044)

def cData13046 : TypedTerm cData13021 cData4 :=
  (.mul cData13023 cData13045)

def cData13047 : TypedTerm cData13019 cData4 :=
  (.sum cData13020 cData13046)

def cData13048 : TypedTerm cData13012 cData6 :=
  (.lam cData13047)

def cData13049 : TypedFormula cData13012 :=
  (.eq cData13018 cData13048)

def cData13050 : TypedTerm cData13012 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13051 : TypedTerm cData13012 cData12 :=
  (.snd cData13050)

def cData13052 : TypedTerm cData13012 cData11 :=
  (.snd cData13051)

def cData13053 : TypedTerm cData13012 cData10 :=
  (.snd cData13052)

def cData13054 : TypedTerm cData13012 cData9 :=
  (.snd cData13053)

def cData13055 : TypedTerm cData13012 cData6 :=
  (.app cData13054 cData13017)

def cData13056 : TypedTerm cData13021 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData13057 : TypedTerm cData13021 cData11 :=
  (.snd cData13056)

def cData13058 : TypedTerm cData13021 cData10 :=
  (.snd cData13057)

def cData13059 : TypedTerm cData13021 cData5 :=
  (.fst cData13058)

def cData13060 : TypedTerm cData13021 cData4 :=
  (.fst cData13059)

def cData13061 : TypedTerm cData13021 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13062 : TypedTerm cData13021 cData4 :=
  (.fst cData13061)

def cData13063 : TypedTerm cData13021 cData4 :=
  (.star cData13062)

def cData13064 : TypedTerm cData13021 cData4 :=
  (.mul cData13060 cData13063)

def cData13065 : TypedTerm cData13021 cData4 :=
  (.star cData13060)

def cData13066 : TypedTerm cData13021 cData4 :=
  (.mul cData13062 cData13065)

def cData13067 : TypedTerm cData13021 cData4 :=
  (.neg cData13066)

def cData13068 : TypedTerm cData13021 cData4 :=
  (.add cData13064 cData13067)

def cData13069 : TypedTerm cData13021 cData4 :=
  (.snd cData13059)

def cData13070 : TypedTerm cData13021 cData4 :=
  (.snd cData13061)

def cData13071 : TypedTerm cData13021 cData4 :=
  (.star cData13070)

def cData13072 : TypedTerm cData13021 cData4 :=
  (.mul cData13069 cData13071)

def cData13073 : TypedTerm cData13021 cData4 :=
  (.star cData13069)

def cData13074 : TypedTerm cData13021 cData4 :=
  (.mul cData13070 cData13073)

def cData13075 : TypedTerm cData13021 cData4 :=
  (.neg cData13074)

def cData13076 : TypedTerm cData13021 cData4 :=
  (.add cData13072 cData13075)

def cData13077 : TypedTerm cData13021 cData4 :=
  (.add cData13068 cData13076)

def cData13078 : TypedTerm cData13021 cData4 :=
  (.add cData13068 cData13077)

def cData13079 : TypedTerm cData13021 cData4 :=
  (.mul cData13078 cData13029)

def cData13080 : TypedTerm cData13021 cData4 :=
  (.mul cData13060 cData13071)

def cData13081 : TypedTerm cData13021 cData4 :=
  (.mul cData13062 cData13073)

def cData13082 : TypedTerm cData13021 cData4 :=
  (.neg cData13081)

def cData13083 : TypedTerm cData13021 cData4 :=
  (.add cData13080 cData13082)

def cData13084 : TypedTerm cData13021 cData4 :=
  (.mul cData13083 cData13033)

def cData13085 : TypedTerm cData13021 cData4 :=
  (.add cData13079 cData13084)

def cData13086 : TypedTerm cData13021 cData4 :=
  (.mul cData13069 cData13063)

def cData13087 : TypedTerm cData13021 cData4 :=
  (.mul cData13070 cData13065)

def cData13088 : TypedTerm cData13021 cData4 :=
  (.neg cData13087)

def cData13089 : TypedTerm cData13021 cData4 :=
  (.add cData13086 cData13088)

def cData13090 : TypedTerm cData13021 cData4 :=
  (.mul cData13089 cData13029)

def cData13091 : TypedTerm cData13021 cData4 :=
  (.add cData13076 cData13077)

def cData13092 : TypedTerm cData13021 cData4 :=
  (.mul cData13091 cData13033)

def cData13093 : TypedTerm cData13021 cData4 :=
  (.add cData13090 cData13092)

def cData13094 : TypedTerm cData13021 cData5 :=
  (.pair cData13085 cData13093)

def cData13095 : TypedTerm cData13021 cData4 :=
  (.fst cData13094)

def cData13096 : TypedTerm cData13021 cData4 :=
  (.star cData13095)

def cData13097 : TypedTerm cData13021 cData4 :=
  (.mul cData13027 cData13096)

def cData13098 : TypedTerm cData13021 cData4 :=
  (.snd cData13094)

def cData13099 : TypedTerm cData13021 cData4 :=
  (.star cData13098)

def cData13100 : TypedTerm cData13021 cData4 :=
  (.mul cData13032 cData13099)

def cData13101 : TypedTerm cData13021 cData4 :=
  (.add cData13097 cData13100)

def cData13102 : TypedTerm cData13021 cData4 :=
  (.add cData13025 cData13101)

def cData13103 : TypedTerm cData13021 cData4 :=
  (.mul cData13102 cData13102)

def cData13104 : TypedTerm cData13021 cData4 :=
  (.mul cData13103 cData13102)

def cData13105 : TypedTerm cData13021 cData4 :=
  (.neg cData13101)

def cData13106 : TypedTerm cData13021 cData4 :=
  (.add cData13025 cData13105)

def cData13107 : TypedTerm cData13021 cData4 :=
  (.mul cData13106 cData13106)

def cData13108 : TypedTerm cData13021 cData4 :=
  (.mul cData13107 cData13106)

def cData13109 : TypedTerm cData13021 cData4 :=
  (.inv cData13108)

def cData13110 : TypedTerm cData13021 cData4 :=
  (.ite cData13024 cData13104 cData13109)

def cData13111 : TypedTerm cData13021 cData4 :=
  (.mul cData13023 cData13110)

def cData13112 : TypedTerm cData13019 cData4 :=
  (.sum cData13020 cData13111)

def cData13113 : TypedTerm cData13012 cData6 :=
  (.lam cData13112)

def cData13114 : TypedFormula cData13012 :=
  (.eq cData13055 cData13113)

def cData13115 : TypedFormula cData13012 :=
  (.imp cData13049 cData13114)

def cData13116 : TypedFormula cData13011 :=
  (.all cData16 cData13115)

def cData13117 : TypedFormula cData12830 :=
  (.all cData8 cData13116)

def cData13118 : TypedFormula cData12830 :=
  (.conj cData13010 cData13117)

def cData13119 : TypedFormula cData12830 :=
  (.conj cData12979 cData13118)

def cData13120 : TypedFormula cData12830 :=
  (.conj cData12976 cData13119)

def cData13121 : TypedFormula cData12830 :=
  (.conj cData12973 cData13120)

def cData13122 : TypedFormula cData12830 :=
  (.conj cData12853 cData13121)

def cData13123 : TypedFormula cData12788 :=
  (.ex cData5 cData13122)

def cData13124 : TypedFormula cData12788 :=
  (.conj cData12912 cData13123)

def cData13125 : TypedFormula cData12788 :=
  (.conj cData12866 cData13124)

def cData13126 : TypedTerm cData12790 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData13127 : TypedTerm cData12790 cData12 :=
  (.snd cData13126)

def cData13128 : TypedTerm cData12790 cData11 :=
  (.snd cData13127)

def cData13129 : TypedTerm cData12790 cData10 :=
  (.snd cData13128)

def cData13130 : TypedTerm cData12790 cData9 :=
  (.snd cData13129)

def cData13131 : TypedTerm cData12790 cData6 :=
  (.app cData13130 cData12795)

def cData13132 : TypedFormula cData12790 :=
  (.eq cData13131 cData12826)

def cData13133 : TypedFormula cData12789 :=
  (.ex cData16 cData13132)

def cData13134 : TypedFormula cData12788 :=
  (.all cData8 cData13133)

def cData13135 : TypedTerm cData12830 cData105 :=
  (.bound (.succ .zero))

def cData13136 : TypedTerm cData12830 cData7 :=
  (.fst cData13135)

def cData13137 : TypedFormula cData12830 :=
  (.eq cData13136 cData12972)

def cData13138 : TypedTerm cData12830 cData12 :=
  (.snd cData13135)

def cData13139 : TypedTerm cData12830 cData7 :=
  (.fst cData13138)

def cData13140 : TypedFormula cData12830 :=
  (.eq cData13139 cData13136)

def cData13141 : TypedTerm cData12830 cData11 :=
  (.snd cData13138)

def cData13142 : TypedTerm cData12830 cData4 :=
  (.fst cData13141)

def cData13143 : TypedFormula cData12830 :=
  (.eq cData13142 cData12851)

def cData13144 : TypedTerm cData12830 cData10 :=
  (.snd cData13141)

def cData13145 : TypedTerm cData12830 cData5 :=
  (.fst cData13144)

def cData13146 : TypedFormula cData12830 :=
  (.eq cData13145 cData13009)

def cData13147 : TypedTerm cData13012 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData13148 : TypedTerm cData13012 cData12 :=
  (.snd cData13147)

def cData13149 : TypedTerm cData13012 cData11 :=
  (.snd cData13148)

def cData13150 : TypedTerm cData13012 cData10 :=
  (.snd cData13149)

def cData13151 : TypedTerm cData13012 cData9 :=
  (.snd cData13150)

def cData13152 : TypedTerm cData13012 cData6 :=
  (.app cData13151 cData13017)

def cData13153 : TypedFormula cData13012 :=
  (.eq cData13152 cData13113)

def cData13154 : TypedFormula cData13012 :=
  (.imp cData13049 cData13153)

def cData13155 : TypedFormula cData13011 :=
  (.all cData16 cData13154)

def cData13156 : TypedFormula cData12830 :=
  (.all cData8 cData13155)

def cData13157 : TypedFormula cData12830 :=
  (.conj cData13146 cData13156)

def cData13158 : TypedFormula cData12830 :=
  (.conj cData13143 cData13157)

def cData13159 : TypedFormula cData12830 :=
  (.conj cData13140 cData13158)

def cData13160 : TypedFormula cData12830 :=
  (.conj cData13137 cData13159)

def cData13161 : TypedFormula cData12830 :=
  (.conj cData12853 cData13160)

def cData13162 : TypedFormula cData12788 :=
  (.ex cData5 cData13161)

def cData13163 : TypedFormula cData12788 :=
  (.conj cData12912 cData13162)

def cData13164 : TypedFormula cData12788 :=
  (.conj cData13134 cData13163)

def cData13165 : TypedTerm cData12788 cData105 :=
  (.bound (.succ .zero))

def cData13166 : TypedTerm cData12788 cData105 :=
  (.bound .zero)

def cData13167 : TypedFormula cData12788 :=
  (.eq cData13165 cData13166)

def cData13168 : TypedFormula cData12788 :=
  (.imp cData13164 cData13167)

def cData13169 : TypedFormula cData12788 :=
  (.imp cData13125 cData13168)

def cData13170 : TypedFormula cData12788 :=
  (.imp cData12857 cData13169)

def cData13171 : TypedFormula cData12788 :=
  (.imp cData12829 cData13170)

def cData13172 : TypedFormula cData12787 :=
  (.all cData105 cData13171)

def cData13173 : TypedFormula cData12786 :=
  (.all cData105 cData13172)

def cData13174 : TypedFormula cData12785 :=
  (.all cData5 cData13173)

def cData13175 : TypedFormula cData12784 :=
  (.all cData12 cData13174)

def cData13176 : TypedFormula cData1330 :=
  (.all cData2 cData13175)

def cData13177 : List Ty :=
  [cData8, cData2, cData105, cData5, cData12, cData2]

def cData13178 : List Ty :=
  [cData16, cData8, cData2, cData105, cData5, cData12, cData2]

def cData13179 : TypedTerm cData13178 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData13180 : TypedTerm cData13178 cData12 :=
  (.snd cData13179)

def cData13181 : TypedTerm cData13178 cData11 :=
  (.snd cData13180)

def cData13182 : TypedTerm cData13178 cData10 :=
  (.snd cData13181)

def cData13183 : TypedTerm cData13178 cData9 :=
  (.snd cData13182)

def cData13184 : TypedTerm cData13178 cData8 :=
  (.bound (.succ .zero))

def cData13185 : TypedTerm cData13178 cData6 :=
  (.app cData13183 cData13184)

def cData13186 : List Ty :=
  [cData5, cData16, cData8, cData2, cData105, cData5, cData12, cData2]

def cData13187 : TypedTerm cData13186 cData16 :=
  (.bound (.succ .zero))

def cData13188 : List Ty :=
  [cData15, cData5, cData16, cData8, cData2, cData105, cData5, cData12, cData2]

def cData13189 : TypedTerm cData13188 cData15 :=
  (.bound .zero)

def cData13190 : TypedTerm cData13188 cData4 :=
  (.fst cData13189)

def cData13191 : TypedTerm cData13188 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData13192 : TypedTerm cData13188 cData4 :=
  .one

def cData13193 : TypedTerm cData13188 cData5 :=
  (.bound (.succ .zero))

def cData13194 : TypedTerm cData13188 cData4 :=
  (.fst cData13193)

def cData13195 : TypedTerm cData13188 cData5 :=
  (.snd cData13189)

def cData13196 : TypedTerm cData13188 cData4 :=
  (.fst cData13195)

def cData13197 : TypedTerm cData13188 cData4 :=
  (.star cData13196)

def cData13198 : TypedTerm cData13188 cData4 :=
  (.mul cData13194 cData13197)

def cData13199 : TypedTerm cData13188 cData4 :=
  (.snd cData13193)

def cData13200 : TypedTerm cData13188 cData4 :=
  (.snd cData13195)

def cData13201 : TypedTerm cData13188 cData4 :=
  (.star cData13200)

def cData13202 : TypedTerm cData13188 cData4 :=
  (.mul cData13199 cData13201)

def cData13203 : TypedTerm cData13188 cData4 :=
  (.add cData13198 cData13202)

def cData13204 : TypedTerm cData13188 cData4 :=
  (.add cData13192 cData13203)

def cData13205 : TypedTerm cData13188 cData4 :=
  (.mul cData13204 cData13204)

def cData13206 : TypedTerm cData13188 cData4 :=
  (.mul cData13205 cData13204)

def cData13207 : TypedTerm cData13188 cData4 :=
  (.neg cData13203)

def cData13208 : TypedTerm cData13188 cData4 :=
  (.add cData13192 cData13207)

def cData13209 : TypedTerm cData13188 cData4 :=
  (.mul cData13208 cData13208)

def cData13210 : TypedTerm cData13188 cData4 :=
  (.mul cData13209 cData13208)

def cData13211 : TypedTerm cData13188 cData4 :=
  (.inv cData13210)

def cData13212 : TypedTerm cData13188 cData4 :=
  (.ite cData13191 cData13206 cData13211)

def cData13213 : TypedTerm cData13188 cData4 :=
  (.mul cData13190 cData13212)

def cData13214 : TypedTerm cData13186 cData4 :=
  (.sum cData13187 cData13213)

def cData13215 : TypedTerm cData13178 cData6 :=
  (.lam cData13214)

def cData13216 : TypedFormula cData13178 :=
  (.eq cData13185 cData13215)

def cData13217 : TypedFormula cData13177 :=
  (.ex cData16 cData13216)

def cData13218 : TypedFormula cData12784 :=
  (.all cData8 cData13217)

def cData13219 : TypedTerm cData12784 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData13220 : TypedTerm cData12784 cData7 :=
  (.fst cData13219)

def cData13221 : List Ty :=
  [cData5, cData2, cData105, cData5, cData12, cData2]

def cData13222 : List Ty :=
  [cData5, cData5, cData2, cData105, cData5, cData12, cData2]

def cData13223 : TypedTerm cData13222 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData13224 : TypedTerm cData13222 cData4 :=
  .one

def cData13225 : TypedTerm cData13222 cData5 :=
  (.bound (.succ .zero))

def cData13226 : TypedTerm cData13222 cData4 :=
  (.fst cData13225)

def cData13227 : TypedTerm cData13222 cData5 :=
  (.bound .zero)

def cData13228 : TypedTerm cData13222 cData4 :=
  (.fst cData13227)

def cData13229 : TypedTerm cData13222 cData4 :=
  (.star cData13228)

def cData13230 : TypedTerm cData13222 cData4 :=
  (.mul cData13226 cData13229)

def cData13231 : TypedTerm cData13222 cData4 :=
  (.snd cData13225)

def cData13232 : TypedTerm cData13222 cData4 :=
  (.snd cData13227)

def cData13233 : TypedTerm cData13222 cData4 :=
  (.star cData13232)

def cData13234 : TypedTerm cData13222 cData4 :=
  (.mul cData13231 cData13233)

def cData13235 : TypedTerm cData13222 cData4 :=
  (.add cData13230 cData13234)

def cData13236 : TypedTerm cData13222 cData4 :=
  (.add cData13224 cData13235)

def cData13237 : TypedTerm cData13222 cData4 :=
  (.mul cData13236 cData13236)

def cData13238 : TypedTerm cData13222 cData4 :=
  (.mul cData13237 cData13236)

def cData13239 : TypedTerm cData13222 cData4 :=
  (.neg cData13235)

def cData13240 : TypedTerm cData13222 cData4 :=
  (.add cData13224 cData13239)

def cData13241 : TypedTerm cData13222 cData4 :=
  (.mul cData13240 cData13240)

def cData13242 : TypedTerm cData13222 cData4 :=
  (.mul cData13241 cData13240)

def cData13243 : TypedTerm cData13222 cData4 :=
  (.inv cData13242)

def cData13244 : TypedTerm cData13222 cData4 :=
  (.ite cData13223 cData13238 cData13243)

def cData13245 : TypedTerm cData13221 cData6 :=
  (.lam cData13244)

def cData13246 : TypedTerm cData12784 cData7 :=
  (.lam cData13245)

def cData13247 : TypedFormula cData12784 :=
  (.eq cData13220 cData13246)

def cData13248 : TypedTerm cData12784 cData11 :=
  (.snd cData13219)

def cData13249 : TypedTerm cData12784 cData4 :=
  (.fst cData13248)

def cData13250 : TypedTerm cData12784 cData4 :=
  (.star cData13249)

def cData13251 : TypedTerm cData12784 cData4 :=
  (.mul cData13250 cData13249)

def cData13252 : TypedTerm cData12784 cData4 :=
  .one

def cData13253 : TypedFormula cData12784 :=
  (.eq cData13251 cData13252)

def cData13254 : TypedTerm cData12784 cData10 :=
  (.snd cData13248)

def cData13255 : TypedTerm cData12784 cData5 :=
  (.fst cData13254)

def cData13256 : TypedTerm cData12784 cData4 :=
  (.fst cData13255)

def cData13257 : TypedTerm cData12784 cData4 :=
  (.star cData13256)

def cData13258 : TypedTerm cData12784 cData4 :=
  (.mul cData13257 cData13256)

def cData13259 : TypedTerm cData12784 cData4 :=
  (.snd cData13255)

def cData13260 : TypedTerm cData12784 cData4 :=
  (.star cData13259)

def cData13261 : TypedTerm cData12784 cData4 :=
  (.mul cData13260 cData13259)

def cData13262 : TypedTerm cData12784 cData4 :=
  (.add cData13258 cData13261)

def cData13263 : TypedFormula cData12784 :=
  (.eq cData13262 cData13252)

def cData13264 : TypedFormula cData12784 :=
  (.conj cData13253 cData13263)

def cData13265 : TypedFormula cData12784 :=
  (.conj cData13247 cData13264)

def cData13266 : TypedTerm cData13221 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13267 : TypedTerm cData13221 cData11 :=
  (.snd cData13266)

def cData13268 : TypedTerm cData13221 cData10 :=
  (.snd cData13267)

def cData13269 : TypedTerm cData13221 cData5 :=
  (.fst cData13268)

def cData13270 : TypedTerm cData13221 cData4 :=
  (.fst cData13269)

def cData13271 : TypedTerm cData13221 cData4 :=
  (.star cData13270)

def cData13272 : TypedTerm cData13221 cData5 :=
  (.bound .zero)

def cData13273 : TypedTerm cData13221 cData4 :=
  (.fst cData13272)

def cData13274 : TypedTerm cData13221 cData4 :=
  (.mul cData13271 cData13273)

def cData13275 : TypedTerm cData13221 cData4 :=
  (.snd cData13269)

def cData13276 : TypedTerm cData13221 cData4 :=
  (.star cData13275)

def cData13277 : TypedTerm cData13221 cData4 :=
  (.snd cData13272)

def cData13278 : TypedTerm cData13221 cData4 :=
  (.mul cData13276 cData13277)

def cData13279 : TypedTerm cData13221 cData4 :=
  (.add cData13274 cData13278)

def cData13280 : TypedTerm cData13221 cData4 :=
  .zero

def cData13281 : TypedFormula cData13221 :=
  (.eq cData13279 cData13280)

def cData13282 : TypedTerm cData13221 cData4 :=
  (.mul cData13270 cData13277)

def cData13283 : TypedTerm cData13221 cData4 :=
  (.mul cData13275 cData13273)

def cData13284 : TypedTerm cData13221 cData4 :=
  (.neg cData13283)

def cData13285 : TypedTerm cData13221 cData4 :=
  (.add cData13282 cData13284)

def cData13286 : TypedTerm cData13221 cData4 :=
  (.fst cData13267)

def cData13287 : TypedFormula cData13221 :=
  (.eq cData13285 cData13286)

def cData13288 : TypedFormula cData13221 :=
  (.conj cData13281 cData13287)

def cData13289 : TypedTerm cData13221 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData13290 : TypedTerm cData13221 cData7 :=
  (.fst cData13289)

def cData13291 : List Ty :=
  [cData5, cData5, cData5, cData2, cData105, cData5, cData12, cData2]

def cData13292 : TypedTerm cData13291 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData13293 : TypedTerm cData13291 cData7 :=
  (.fst cData13292)

def cData13294 : TypedTerm cData13291 cData11 :=
  (.snd cData13292)

def cData13295 : TypedTerm cData13291 cData10 :=
  (.snd cData13294)

def cData13296 : TypedTerm cData13291 cData5 :=
  (.fst cData13295)

def cData13297 : TypedTerm cData13291 cData4 :=
  (.fst cData13296)

def cData13298 : TypedTerm cData13291 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData13299 : TypedTerm cData13291 cData4 :=
  (.fst cData13298)

def cData13300 : TypedTerm cData13291 cData4 :=
  (.star cData13299)

def cData13301 : TypedTerm cData13291 cData4 :=
  (.mul cData13297 cData13300)

def cData13302 : TypedTerm cData13291 cData4 :=
  (.star cData13297)

def cData13303 : TypedTerm cData13291 cData4 :=
  (.mul cData13299 cData13302)

def cData13304 : TypedTerm cData13291 cData4 :=
  (.neg cData13303)

def cData13305 : TypedTerm cData13291 cData4 :=
  (.add cData13301 cData13304)

def cData13306 : TypedTerm cData13291 cData4 :=
  (.snd cData13296)

def cData13307 : TypedTerm cData13291 cData4 :=
  (.snd cData13298)

def cData13308 : TypedTerm cData13291 cData4 :=
  (.star cData13307)

def cData13309 : TypedTerm cData13291 cData4 :=
  (.mul cData13306 cData13308)

def cData13310 : TypedTerm cData13291 cData4 :=
  (.star cData13306)

def cData13311 : TypedTerm cData13291 cData4 :=
  (.mul cData13307 cData13310)

def cData13312 : TypedTerm cData13291 cData4 :=
  (.neg cData13311)

def cData13313 : TypedTerm cData13291 cData4 :=
  (.add cData13309 cData13312)

def cData13314 : TypedTerm cData13291 cData4 :=
  (.add cData13305 cData13313)

def cData13315 : TypedTerm cData13291 cData4 :=
  (.add cData13305 cData13314)

def cData13316 : TypedTerm cData13291 cData5 :=
  (.bound (.succ .zero))

def cData13317 : TypedTerm cData13291 cData4 :=
  (.fst cData13316)

def cData13318 : TypedTerm cData13291 cData4 :=
  (.mul cData13315 cData13317)

def cData13319 : TypedTerm cData13291 cData4 :=
  (.mul cData13297 cData13308)

def cData13320 : TypedTerm cData13291 cData4 :=
  (.mul cData13299 cData13310)

def cData13321 : TypedTerm cData13291 cData4 :=
  (.neg cData13320)

def cData13322 : TypedTerm cData13291 cData4 :=
  (.add cData13319 cData13321)

def cData13323 : TypedTerm cData13291 cData4 :=
  (.snd cData13316)

def cData13324 : TypedTerm cData13291 cData4 :=
  (.mul cData13322 cData13323)

def cData13325 : TypedTerm cData13291 cData4 :=
  (.add cData13318 cData13324)

def cData13326 : TypedTerm cData13291 cData4 :=
  (.mul cData13306 cData13300)

def cData13327 : TypedTerm cData13291 cData4 :=
  (.mul cData13307 cData13302)

def cData13328 : TypedTerm cData13291 cData4 :=
  (.neg cData13327)

def cData13329 : TypedTerm cData13291 cData4 :=
  (.add cData13326 cData13328)

def cData13330 : TypedTerm cData13291 cData4 :=
  (.mul cData13329 cData13317)

def cData13331 : TypedTerm cData13291 cData4 :=
  (.add cData13313 cData13314)

def cData13332 : TypedTerm cData13291 cData4 :=
  (.mul cData13331 cData13323)

def cData13333 : TypedTerm cData13291 cData4 :=
  (.add cData13330 cData13332)

def cData13334 : TypedTerm cData13291 cData5 :=
  (.pair cData13325 cData13333)

def cData13335 : TypedTerm cData13291 cData6 :=
  (.app cData13293 cData13334)

def cData13336 : TypedTerm cData13291 cData5 :=
  (.bound .zero)

def cData13337 : TypedTerm cData13291 cData4 :=
  (.fst cData13336)

def cData13338 : TypedTerm cData13291 cData4 :=
  (.mul cData13315 cData13337)

def cData13339 : TypedTerm cData13291 cData4 :=
  (.snd cData13336)

def cData13340 : TypedTerm cData13291 cData4 :=
  (.mul cData13322 cData13339)

def cData13341 : TypedTerm cData13291 cData4 :=
  (.add cData13338 cData13340)

def cData13342 : TypedTerm cData13291 cData4 :=
  (.mul cData13329 cData13337)

def cData13343 : TypedTerm cData13291 cData4 :=
  (.mul cData13331 cData13339)

def cData13344 : TypedTerm cData13291 cData4 :=
  (.add cData13342 cData13343)

def cData13345 : TypedTerm cData13291 cData5 :=
  (.pair cData13341 cData13344)

def cData13346 : TypedTerm cData13291 cData4 :=
  (.app cData13335 cData13345)

def cData13347 : TypedTerm cData13222 cData6 :=
  (.lam cData13346)

def cData13348 : TypedTerm cData13221 cData7 :=
  (.lam cData13347)

def cData13349 : TypedFormula cData13221 :=
  (.eq cData13290 cData13348)

def cData13350 : TypedTerm cData13221 cData12 :=
  (.snd cData13289)

def cData13351 : TypedTerm cData13221 cData7 :=
  (.fst cData13350)

def cData13352 : TypedFormula cData13221 :=
  (.eq cData13351 cData13290)

def cData13353 : TypedTerm cData13221 cData11 :=
  (.snd cData13350)

def cData13354 : TypedTerm cData13221 cData4 :=
  (.fst cData13353)

def cData13355 : TypedFormula cData13221 :=
  (.eq cData13354 cData13286)

def cData13356 : TypedTerm cData13221 cData10 :=
  (.snd cData13353)

def cData13357 : TypedTerm cData13221 cData5 :=
  (.fst cData13356)

def cData13358 : TypedTerm cData13221 cData4 :=
  (.star cData13273)

def cData13359 : TypedTerm cData13221 cData4 :=
  (.mul cData13270 cData13358)

def cData13360 : TypedTerm cData13221 cData4 :=
  (.mul cData13273 cData13271)

def cData13361 : TypedTerm cData13221 cData4 :=
  (.neg cData13360)

def cData13362 : TypedTerm cData13221 cData4 :=
  (.add cData13359 cData13361)

def cData13363 : TypedTerm cData13221 cData4 :=
  (.star cData13277)

def cData13364 : TypedTerm cData13221 cData4 :=
  (.mul cData13275 cData13363)

def cData13365 : TypedTerm cData13221 cData4 :=
  (.mul cData13277 cData13276)

def cData13366 : TypedTerm cData13221 cData4 :=
  (.neg cData13365)

def cData13367 : TypedTerm cData13221 cData4 :=
  (.add cData13364 cData13366)

def cData13368 : TypedTerm cData13221 cData4 :=
  (.add cData13362 cData13367)

def cData13369 : TypedTerm cData13221 cData4 :=
  (.add cData13362 cData13368)

def cData13370 : TypedTerm cData13221 cData4 :=
  (.mul cData13369 cData13270)

def cData13371 : TypedTerm cData13221 cData4 :=
  (.mul cData13270 cData13363)

def cData13372 : TypedTerm cData13221 cData4 :=
  (.mul cData13273 cData13276)

def cData13373 : TypedTerm cData13221 cData4 :=
  (.neg cData13372)

def cData13374 : TypedTerm cData13221 cData4 :=
  (.add cData13371 cData13373)

def cData13375 : TypedTerm cData13221 cData4 :=
  (.mul cData13374 cData13275)

def cData13376 : TypedTerm cData13221 cData4 :=
  (.add cData13370 cData13375)

def cData13377 : TypedTerm cData13221 cData4 :=
  (.mul cData13275 cData13358)

def cData13378 : TypedTerm cData13221 cData4 :=
  (.mul cData13277 cData13271)

def cData13379 : TypedTerm cData13221 cData4 :=
  (.neg cData13378)

def cData13380 : TypedTerm cData13221 cData4 :=
  (.add cData13377 cData13379)

def cData13381 : TypedTerm cData13221 cData4 :=
  (.mul cData13380 cData13270)

def cData13382 : TypedTerm cData13221 cData4 :=
  (.add cData13367 cData13368)

def cData13383 : TypedTerm cData13221 cData4 :=
  (.mul cData13382 cData13275)

def cData13384 : TypedTerm cData13221 cData4 :=
  (.add cData13381 cData13383)

def cData13385 : TypedTerm cData13221 cData5 :=
  (.pair cData13376 cData13384)

def cData13386 : TypedFormula cData13221 :=
  (.eq cData13357 cData13385)

def cData13387 : List Ty :=
  [cData8, cData5, cData2, cData105, cData5, cData12, cData2]

def cData13388 : List Ty :=
  [cData16, cData8, cData5, cData2, cData105, cData5, cData12, cData2]

def cData13389 : TypedTerm cData13388 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData13390 : TypedTerm cData13388 cData11 :=
  (.snd cData13389)

def cData13391 : TypedTerm cData13388 cData10 :=
  (.snd cData13390)

def cData13392 : TypedTerm cData13388 cData9 :=
  (.snd cData13391)

def cData13393 : TypedTerm cData13388 cData8 :=
  (.bound (.succ .zero))

def cData13394 : TypedTerm cData13388 cData6 :=
  (.app cData13392 cData13393)

def cData13395 : List Ty :=
  [cData5, cData16, cData8, cData5, cData2, cData105, cData5, cData12, cData2]

def cData13396 : TypedTerm cData13395 cData16 :=
  (.bound (.succ .zero))

def cData13397 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData2, cData105, cData5, cData12, cData2]

def cData13398 : TypedTerm cData13397 cData15 :=
  (.bound .zero)

def cData13399 : TypedTerm cData13397 cData4 :=
  (.fst cData13398)

def cData13400 : TypedTerm cData13397 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData13401 : TypedTerm cData13397 cData4 :=
  .one

def cData13402 : TypedTerm cData13397 cData5 :=
  (.bound (.succ .zero))

def cData13403 : TypedTerm cData13397 cData4 :=
  (.fst cData13402)

def cData13404 : TypedTerm cData13397 cData5 :=
  (.snd cData13398)

def cData13405 : TypedTerm cData13397 cData4 :=
  (.fst cData13404)

def cData13406 : TypedTerm cData13397 cData4 :=
  (.star cData13405)

def cData13407 : TypedTerm cData13397 cData4 :=
  (.mul cData13403 cData13406)

def cData13408 : TypedTerm cData13397 cData4 :=
  (.snd cData13402)

def cData13409 : TypedTerm cData13397 cData4 :=
  (.snd cData13404)

def cData13410 : TypedTerm cData13397 cData4 :=
  (.star cData13409)

def cData13411 : TypedTerm cData13397 cData4 :=
  (.mul cData13408 cData13410)

def cData13412 : TypedTerm cData13397 cData4 :=
  (.add cData13407 cData13411)

def cData13413 : TypedTerm cData13397 cData4 :=
  (.add cData13401 cData13412)

def cData13414 : TypedTerm cData13397 cData4 :=
  (.mul cData13413 cData13413)

def cData13415 : TypedTerm cData13397 cData4 :=
  (.mul cData13414 cData13413)

def cData13416 : TypedTerm cData13397 cData4 :=
  (.neg cData13412)

def cData13417 : TypedTerm cData13397 cData4 :=
  (.add cData13401 cData13416)

def cData13418 : TypedTerm cData13397 cData4 :=
  (.mul cData13417 cData13417)

def cData13419 : TypedTerm cData13397 cData4 :=
  (.mul cData13418 cData13417)

def cData13420 : TypedTerm cData13397 cData4 :=
  (.inv cData13419)

def cData13421 : TypedTerm cData13397 cData4 :=
  (.ite cData13400 cData13415 cData13420)

def cData13422 : TypedTerm cData13397 cData4 :=
  (.mul cData13399 cData13421)

def cData13423 : TypedTerm cData13395 cData4 :=
  (.sum cData13396 cData13422)

def cData13424 : TypedTerm cData13388 cData6 :=
  (.lam cData13423)

def cData13425 : TypedFormula cData13388 :=
  (.eq cData13394 cData13424)

def cData13426 : TypedTerm cData13388 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13427 : TypedTerm cData13388 cData12 :=
  (.snd cData13426)

def cData13428 : TypedTerm cData13388 cData11 :=
  (.snd cData13427)

def cData13429 : TypedTerm cData13388 cData10 :=
  (.snd cData13428)

def cData13430 : TypedTerm cData13388 cData9 :=
  (.snd cData13429)

def cData13431 : TypedTerm cData13388 cData6 :=
  (.app cData13430 cData13393)

def cData13432 : TypedTerm cData13397 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData13433 : TypedTerm cData13397 cData11 :=
  (.snd cData13432)

def cData13434 : TypedTerm cData13397 cData10 :=
  (.snd cData13433)

def cData13435 : TypedTerm cData13397 cData5 :=
  (.fst cData13434)

def cData13436 : TypedTerm cData13397 cData4 :=
  (.fst cData13435)

def cData13437 : TypedTerm cData13397 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13438 : TypedTerm cData13397 cData4 :=
  (.fst cData13437)

def cData13439 : TypedTerm cData13397 cData4 :=
  (.star cData13438)

def cData13440 : TypedTerm cData13397 cData4 :=
  (.mul cData13436 cData13439)

def cData13441 : TypedTerm cData13397 cData4 :=
  (.star cData13436)

def cData13442 : TypedTerm cData13397 cData4 :=
  (.mul cData13438 cData13441)

def cData13443 : TypedTerm cData13397 cData4 :=
  (.neg cData13442)

def cData13444 : TypedTerm cData13397 cData4 :=
  (.add cData13440 cData13443)

def cData13445 : TypedTerm cData13397 cData4 :=
  (.snd cData13435)

def cData13446 : TypedTerm cData13397 cData4 :=
  (.snd cData13437)

def cData13447 : TypedTerm cData13397 cData4 :=
  (.star cData13446)

def cData13448 : TypedTerm cData13397 cData4 :=
  (.mul cData13445 cData13447)

def cData13449 : TypedTerm cData13397 cData4 :=
  (.star cData13445)

def cData13450 : TypedTerm cData13397 cData4 :=
  (.mul cData13446 cData13449)

def cData13451 : TypedTerm cData13397 cData4 :=
  (.neg cData13450)

def cData13452 : TypedTerm cData13397 cData4 :=
  (.add cData13448 cData13451)

def cData13453 : TypedTerm cData13397 cData4 :=
  (.add cData13444 cData13452)

def cData13454 : TypedTerm cData13397 cData4 :=
  (.add cData13444 cData13453)

def cData13455 : TypedTerm cData13397 cData4 :=
  (.mul cData13454 cData13405)

def cData13456 : TypedTerm cData13397 cData4 :=
  (.mul cData13436 cData13447)

def cData13457 : TypedTerm cData13397 cData4 :=
  (.mul cData13438 cData13449)

def cData13458 : TypedTerm cData13397 cData4 :=
  (.neg cData13457)

def cData13459 : TypedTerm cData13397 cData4 :=
  (.add cData13456 cData13458)

def cData13460 : TypedTerm cData13397 cData4 :=
  (.mul cData13459 cData13409)

def cData13461 : TypedTerm cData13397 cData4 :=
  (.add cData13455 cData13460)

def cData13462 : TypedTerm cData13397 cData4 :=
  (.mul cData13445 cData13439)

def cData13463 : TypedTerm cData13397 cData4 :=
  (.mul cData13446 cData13441)

def cData13464 : TypedTerm cData13397 cData4 :=
  (.neg cData13463)

def cData13465 : TypedTerm cData13397 cData4 :=
  (.add cData13462 cData13464)

def cData13466 : TypedTerm cData13397 cData4 :=
  (.mul cData13465 cData13405)

def cData13467 : TypedTerm cData13397 cData4 :=
  (.add cData13452 cData13453)

def cData13468 : TypedTerm cData13397 cData4 :=
  (.mul cData13467 cData13409)

def cData13469 : TypedTerm cData13397 cData4 :=
  (.add cData13466 cData13468)

def cData13470 : TypedTerm cData13397 cData5 :=
  (.pair cData13461 cData13469)

def cData13471 : TypedTerm cData13397 cData4 :=
  (.fst cData13470)

def cData13472 : TypedTerm cData13397 cData4 :=
  (.star cData13471)

def cData13473 : TypedTerm cData13397 cData4 :=
  (.mul cData13403 cData13472)

def cData13474 : TypedTerm cData13397 cData4 :=
  (.snd cData13470)

def cData13475 : TypedTerm cData13397 cData4 :=
  (.star cData13474)

def cData13476 : TypedTerm cData13397 cData4 :=
  (.mul cData13408 cData13475)

def cData13477 : TypedTerm cData13397 cData4 :=
  (.add cData13473 cData13476)

def cData13478 : TypedTerm cData13397 cData4 :=
  (.add cData13401 cData13477)

def cData13479 : TypedTerm cData13397 cData4 :=
  (.mul cData13478 cData13478)

def cData13480 : TypedTerm cData13397 cData4 :=
  (.mul cData13479 cData13478)

def cData13481 : TypedTerm cData13397 cData4 :=
  (.neg cData13477)

def cData13482 : TypedTerm cData13397 cData4 :=
  (.add cData13401 cData13481)

def cData13483 : TypedTerm cData13397 cData4 :=
  (.mul cData13482 cData13482)

def cData13484 : TypedTerm cData13397 cData4 :=
  (.mul cData13483 cData13482)

def cData13485 : TypedTerm cData13397 cData4 :=
  (.inv cData13484)

def cData13486 : TypedTerm cData13397 cData4 :=
  (.ite cData13400 cData13480 cData13485)

def cData13487 : TypedTerm cData13397 cData4 :=
  (.mul cData13399 cData13486)

def cData13488 : TypedTerm cData13395 cData4 :=
  (.sum cData13396 cData13487)

def cData13489 : TypedTerm cData13388 cData6 :=
  (.lam cData13488)

def cData13490 : TypedFormula cData13388 :=
  (.eq cData13431 cData13489)

def cData13491 : TypedFormula cData13388 :=
  (.imp cData13425 cData13490)

def cData13492 : TypedFormula cData13387 :=
  (.all cData16 cData13491)

def cData13493 : TypedFormula cData13221 :=
  (.all cData8 cData13492)

def cData13494 : TypedFormula cData13221 :=
  (.conj cData13386 cData13493)

def cData13495 : TypedFormula cData13221 :=
  (.conj cData13355 cData13494)

def cData13496 : TypedFormula cData13221 :=
  (.conj cData13352 cData13495)

def cData13497 : TypedFormula cData13221 :=
  (.conj cData13349 cData13496)

def cData13498 : TypedFormula cData13221 :=
  (.conj cData13288 cData13497)

def cData13499 : TypedFormula cData12784 :=
  (.ex cData5 cData13498)

def cData13500 : TypedFormula cData12784 :=
  (.conj cData13265 cData13499)

def cData13501 : TypedFormula cData12784 :=
  (.conj cData13218 cData13500)

def cData13502 : TypedTerm cData12784 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData13503 : TypedTerm cData12784 cData4 :=
  (.fst cData13502)

def cData13504 : TypedTerm cData12784 cData4 :=
  (.mul cData13257 cData13503)

def cData13505 : TypedTerm cData12784 cData4 :=
  (.snd cData13502)

def cData13506 : TypedTerm cData12784 cData4 :=
  (.mul cData13260 cData13505)

def cData13507 : TypedTerm cData12784 cData4 :=
  (.add cData13504 cData13506)

def cData13508 : TypedTerm cData12784 cData4 :=
  .zero

def cData13509 : TypedFormula cData12784 :=
  (.eq cData13507 cData13508)

def cData13510 : TypedTerm cData12784 cData4 :=
  (.mul cData13256 cData13505)

def cData13511 : TypedTerm cData12784 cData4 :=
  (.mul cData13259 cData13503)

def cData13512 : TypedTerm cData12784 cData4 :=
  (.neg cData13511)

def cData13513 : TypedTerm cData12784 cData4 :=
  (.add cData13510 cData13512)

def cData13514 : TypedFormula cData12784 :=
  (.eq cData13513 cData13249)

def cData13515 : TypedFormula cData12784 :=
  (.conj cData13509 cData13514)

def cData13516 : TypedTerm cData13221 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData13517 : TypedFormula cData13221 :=
  (.eq cData13272 cData13516)

def cData13518 : TypedFormula cData13221 :=
  (.imp cData13288 cData13517)

def cData13519 : TypedFormula cData12784 :=
  (.all cData5 cData13518)

def cData13520 : TypedFormula cData12784 :=
  (.conj cData13515 cData13519)

def cData13521 : TypedTerm cData13178 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData13522 : TypedTerm cData13178 cData11 :=
  (.snd cData13521)

def cData13523 : TypedTerm cData13178 cData10 :=
  (.snd cData13522)

def cData13524 : TypedTerm cData13178 cData9 :=
  (.snd cData13523)

def cData13525 : TypedTerm cData13178 cData6 :=
  (.app cData13524 cData13184)

def cData13526 : TypedFormula cData13178 :=
  (.eq cData13525 cData13215)

def cData13527 : TypedFormula cData13177 :=
  (.ex cData16 cData13526)

def cData13528 : TypedFormula cData12784 :=
  (.all cData8 cData13527)

def cData13529 : TypedFormula cData12784 :=
  (.conj cData13528 cData13265)

def cData13530 : List (TypedFormula cData12784) :=
  [cData13501, cData13520, cData13529]

def cData13531 : List Ty :=
  [cData8, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13532 : List Ty :=
  [cData16, cData8, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13533 : TypedTerm cData13532 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13534 : TypedTerm cData13532 cData12 :=
  (.snd cData13533)

def cData13535 : TypedTerm cData13532 cData11 :=
  (.snd cData13534)

def cData13536 : TypedTerm cData13532 cData10 :=
  (.snd cData13535)

def cData13537 : TypedTerm cData13532 cData9 :=
  (.snd cData13536)

def cData13538 : TypedTerm cData13532 cData8 :=
  (.bound (.succ .zero))

def cData13539 : TypedTerm cData13532 cData6 :=
  (.app cData13537 cData13538)

def cData13540 : List Ty :=
  [cData5, cData16, cData8, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13541 : TypedTerm cData13540 cData16 :=
  (.bound (.succ .zero))

def cData13542 : List Ty :=
  [cData15, cData5, cData16, cData8, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13543 : TypedTerm cData13542 cData15 :=
  (.bound .zero)

def cData13544 : TypedTerm cData13542 cData4 :=
  (.fst cData13543)

def cData13545 : TypedTerm cData13542 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData13546 : TypedTerm cData13542 cData4 :=
  .one

def cData13547 : TypedTerm cData13542 cData5 :=
  (.bound (.succ .zero))

def cData13548 : TypedTerm cData13542 cData4 :=
  (.fst cData13547)

def cData13549 : TypedTerm cData13542 cData5 :=
  (.snd cData13543)

def cData13550 : TypedTerm cData13542 cData4 :=
  (.fst cData13549)

def cData13551 : TypedTerm cData13542 cData4 :=
  (.star cData13550)

def cData13552 : TypedTerm cData13542 cData4 :=
  (.mul cData13548 cData13551)

def cData13553 : TypedTerm cData13542 cData4 :=
  (.snd cData13547)

def cData13554 : TypedTerm cData13542 cData4 :=
  (.snd cData13549)

def cData13555 : TypedTerm cData13542 cData4 :=
  (.star cData13554)

def cData13556 : TypedTerm cData13542 cData4 :=
  (.mul cData13553 cData13555)

def cData13557 : TypedTerm cData13542 cData4 :=
  (.add cData13552 cData13556)

def cData13558 : TypedTerm cData13542 cData4 :=
  (.add cData13546 cData13557)

def cData13559 : TypedTerm cData13542 cData4 :=
  (.mul cData13558 cData13558)

def cData13560 : TypedTerm cData13542 cData4 :=
  (.mul cData13559 cData13558)

def cData13561 : TypedTerm cData13542 cData4 :=
  (.neg cData13557)

def cData13562 : TypedTerm cData13542 cData4 :=
  (.add cData13546 cData13561)

def cData13563 : TypedTerm cData13542 cData4 :=
  (.mul cData13562 cData13562)

def cData13564 : TypedTerm cData13542 cData4 :=
  (.mul cData13563 cData13562)

def cData13565 : TypedTerm cData13542 cData4 :=
  (.inv cData13564)

def cData13566 : TypedTerm cData13542 cData4 :=
  (.ite cData13545 cData13560 cData13565)

def cData13567 : TypedTerm cData13542 cData4 :=
  (.mul cData13544 cData13566)

def cData13568 : TypedTerm cData13540 cData4 :=
  (.sum cData13541 cData13567)

def cData13569 : TypedTerm cData13532 cData6 :=
  (.lam cData13568)

def cData13570 : TypedFormula cData13532 :=
  (.eq cData13539 cData13569)

def cData13571 : TypedFormula cData13531 :=
  (.ex cData16 cData13570)

def cData13572 : TypedFormula cData12785 :=
  (.all cData8 cData13571)

def cData13573 : TypedTerm cData12785 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13574 : TypedTerm cData12785 cData7 :=
  (.fst cData13573)

def cData13575 : List Ty :=
  [cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13576 : TypedTerm cData13575 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData13577 : TypedTerm cData13575 cData4 :=
  .one

def cData13578 : TypedTerm cData13575 cData5 :=
  (.bound (.succ .zero))

def cData13579 : TypedTerm cData13575 cData4 :=
  (.fst cData13578)

def cData13580 : TypedTerm cData13575 cData5 :=
  (.bound .zero)

def cData13581 : TypedTerm cData13575 cData4 :=
  (.fst cData13580)

def cData13582 : TypedTerm cData13575 cData4 :=
  (.star cData13581)

def cData13583 : TypedTerm cData13575 cData4 :=
  (.mul cData13579 cData13582)

def cData13584 : TypedTerm cData13575 cData4 :=
  (.snd cData13578)

def cData13585 : TypedTerm cData13575 cData4 :=
  (.snd cData13580)

def cData13586 : TypedTerm cData13575 cData4 :=
  (.star cData13585)

def cData13587 : TypedTerm cData13575 cData4 :=
  (.mul cData13584 cData13586)

def cData13588 : TypedTerm cData13575 cData4 :=
  (.add cData13583 cData13587)

def cData13589 : TypedTerm cData13575 cData4 :=
  (.add cData13577 cData13588)

def cData13590 : TypedTerm cData13575 cData4 :=
  (.mul cData13589 cData13589)

def cData13591 : TypedTerm cData13575 cData4 :=
  (.mul cData13590 cData13589)

def cData13592 : TypedTerm cData13575 cData4 :=
  (.neg cData13588)

def cData13593 : TypedTerm cData13575 cData4 :=
  (.add cData13577 cData13592)

def cData13594 : TypedTerm cData13575 cData4 :=
  (.mul cData13593 cData13593)

def cData13595 : TypedTerm cData13575 cData4 :=
  (.mul cData13594 cData13593)

def cData13596 : TypedTerm cData13575 cData4 :=
  (.inv cData13595)

def cData13597 : TypedTerm cData13575 cData4 :=
  (.ite cData13576 cData13591 cData13596)

def cData13598 : TypedTerm cData12786 cData6 :=
  (.lam cData13597)

def cData13599 : TypedTerm cData12785 cData7 :=
  (.lam cData13598)

def cData13600 : TypedFormula cData12785 :=
  (.eq cData13574 cData13599)

def cData13601 : TypedTerm cData12785 cData11 :=
  (.snd cData13573)

def cData13602 : TypedTerm cData12785 cData4 :=
  (.fst cData13601)

def cData13603 : TypedTerm cData12785 cData4 :=
  (.star cData13602)

def cData13604 : TypedTerm cData12785 cData4 :=
  (.mul cData13603 cData13602)

def cData13605 : TypedTerm cData12785 cData4 :=
  .one

def cData13606 : TypedFormula cData12785 :=
  (.eq cData13604 cData13605)

def cData13607 : TypedTerm cData12785 cData10 :=
  (.snd cData13601)

def cData13608 : TypedTerm cData12785 cData5 :=
  (.fst cData13607)

def cData13609 : TypedTerm cData12785 cData4 :=
  (.fst cData13608)

def cData13610 : TypedTerm cData12785 cData4 :=
  (.star cData13609)

def cData13611 : TypedTerm cData12785 cData4 :=
  (.mul cData13610 cData13609)

def cData13612 : TypedTerm cData12785 cData4 :=
  (.snd cData13608)

def cData13613 : TypedTerm cData12785 cData4 :=
  (.star cData13612)

def cData13614 : TypedTerm cData12785 cData4 :=
  (.mul cData13613 cData13612)

def cData13615 : TypedTerm cData12785 cData4 :=
  (.add cData13611 cData13614)

def cData13616 : TypedFormula cData12785 :=
  (.eq cData13615 cData13605)

def cData13617 : TypedFormula cData12785 :=
  (.conj cData13606 cData13616)

def cData13618 : TypedFormula cData12785 :=
  (.conj cData13600 cData13617)

def cData13619 : TypedTerm cData12786 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData13620 : TypedTerm cData12786 cData11 :=
  (.snd cData13619)

def cData13621 : TypedTerm cData12786 cData10 :=
  (.snd cData13620)

def cData13622 : TypedTerm cData12786 cData5 :=
  (.fst cData13621)

def cData13623 : TypedTerm cData12786 cData4 :=
  (.fst cData13622)

def cData13624 : TypedTerm cData12786 cData4 :=
  (.star cData13623)

def cData13625 : TypedTerm cData12786 cData5 :=
  (.bound .zero)

def cData13626 : TypedTerm cData12786 cData4 :=
  (.fst cData13625)

def cData13627 : TypedTerm cData12786 cData4 :=
  (.mul cData13624 cData13626)

def cData13628 : TypedTerm cData12786 cData4 :=
  (.snd cData13622)

def cData13629 : TypedTerm cData12786 cData4 :=
  (.star cData13628)

def cData13630 : TypedTerm cData12786 cData4 :=
  (.snd cData13625)

def cData13631 : TypedTerm cData12786 cData4 :=
  (.mul cData13629 cData13630)

def cData13632 : TypedTerm cData12786 cData4 :=
  (.add cData13627 cData13631)

def cData13633 : TypedTerm cData12786 cData4 :=
  .zero

def cData13634 : TypedFormula cData12786 :=
  (.eq cData13632 cData13633)

def cData13635 : TypedTerm cData12786 cData4 :=
  (.mul cData13623 cData13630)

def cData13636 : TypedTerm cData12786 cData4 :=
  (.mul cData13628 cData13626)

def cData13637 : TypedTerm cData12786 cData4 :=
  (.neg cData13636)

def cData13638 : TypedTerm cData12786 cData4 :=
  (.add cData13635 cData13637)

def cData13639 : TypedTerm cData12786 cData4 :=
  (.fst cData13620)

def cData13640 : TypedFormula cData12786 :=
  (.eq cData13638 cData13639)

def cData13641 : TypedFormula cData12786 :=
  (.conj cData13634 cData13640)

def cData13642 : TypedTerm cData12786 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData13643 : TypedTerm cData12786 cData7 :=
  (.fst cData13642)

def cData13644 : List Ty :=
  [cData5, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13645 : TypedTerm cData13644 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData13646 : TypedTerm cData13644 cData7 :=
  (.fst cData13645)

def cData13647 : TypedTerm cData13644 cData11 :=
  (.snd cData13645)

def cData13648 : TypedTerm cData13644 cData10 :=
  (.snd cData13647)

def cData13649 : TypedTerm cData13644 cData5 :=
  (.fst cData13648)

def cData13650 : TypedTerm cData13644 cData4 :=
  (.fst cData13649)

def cData13651 : TypedTerm cData13644 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData13652 : TypedTerm cData13644 cData4 :=
  (.fst cData13651)

def cData13653 : TypedTerm cData13644 cData4 :=
  (.star cData13652)

def cData13654 : TypedTerm cData13644 cData4 :=
  (.mul cData13650 cData13653)

def cData13655 : TypedTerm cData13644 cData4 :=
  (.star cData13650)

def cData13656 : TypedTerm cData13644 cData4 :=
  (.mul cData13652 cData13655)

def cData13657 : TypedTerm cData13644 cData4 :=
  (.neg cData13656)

def cData13658 : TypedTerm cData13644 cData4 :=
  (.add cData13654 cData13657)

def cData13659 : TypedTerm cData13644 cData4 :=
  (.snd cData13649)

def cData13660 : TypedTerm cData13644 cData4 :=
  (.snd cData13651)

def cData13661 : TypedTerm cData13644 cData4 :=
  (.star cData13660)

def cData13662 : TypedTerm cData13644 cData4 :=
  (.mul cData13659 cData13661)

def cData13663 : TypedTerm cData13644 cData4 :=
  (.star cData13659)

def cData13664 : TypedTerm cData13644 cData4 :=
  (.mul cData13660 cData13663)

def cData13665 : TypedTerm cData13644 cData4 :=
  (.neg cData13664)

def cData13666 : TypedTerm cData13644 cData4 :=
  (.add cData13662 cData13665)

def cData13667 : TypedTerm cData13644 cData4 :=
  (.add cData13658 cData13666)

def cData13668 : TypedTerm cData13644 cData4 :=
  (.add cData13658 cData13667)

def cData13669 : TypedTerm cData13644 cData5 :=
  (.bound (.succ .zero))

def cData13670 : TypedTerm cData13644 cData4 :=
  (.fst cData13669)

def cData13671 : TypedTerm cData13644 cData4 :=
  (.mul cData13668 cData13670)

def cData13672 : TypedTerm cData13644 cData4 :=
  (.mul cData13650 cData13661)

def cData13673 : TypedTerm cData13644 cData4 :=
  (.mul cData13652 cData13663)

def cData13674 : TypedTerm cData13644 cData4 :=
  (.neg cData13673)

def cData13675 : TypedTerm cData13644 cData4 :=
  (.add cData13672 cData13674)

def cData13676 : TypedTerm cData13644 cData4 :=
  (.snd cData13669)

def cData13677 : TypedTerm cData13644 cData4 :=
  (.mul cData13675 cData13676)

def cData13678 : TypedTerm cData13644 cData4 :=
  (.add cData13671 cData13677)

def cData13679 : TypedTerm cData13644 cData4 :=
  (.mul cData13659 cData13653)

def cData13680 : TypedTerm cData13644 cData4 :=
  (.mul cData13660 cData13655)

def cData13681 : TypedTerm cData13644 cData4 :=
  (.neg cData13680)

def cData13682 : TypedTerm cData13644 cData4 :=
  (.add cData13679 cData13681)

def cData13683 : TypedTerm cData13644 cData4 :=
  (.mul cData13682 cData13670)

def cData13684 : TypedTerm cData13644 cData4 :=
  (.add cData13666 cData13667)

def cData13685 : TypedTerm cData13644 cData4 :=
  (.mul cData13684 cData13676)

def cData13686 : TypedTerm cData13644 cData4 :=
  (.add cData13683 cData13685)

def cData13687 : TypedTerm cData13644 cData5 :=
  (.pair cData13678 cData13686)

def cData13688 : TypedTerm cData13644 cData6 :=
  (.app cData13646 cData13687)

def cData13689 : TypedTerm cData13644 cData5 :=
  (.bound .zero)

def cData13690 : TypedTerm cData13644 cData4 :=
  (.fst cData13689)

def cData13691 : TypedTerm cData13644 cData4 :=
  (.mul cData13668 cData13690)

def cData13692 : TypedTerm cData13644 cData4 :=
  (.snd cData13689)

def cData13693 : TypedTerm cData13644 cData4 :=
  (.mul cData13675 cData13692)

def cData13694 : TypedTerm cData13644 cData4 :=
  (.add cData13691 cData13693)

def cData13695 : TypedTerm cData13644 cData4 :=
  (.mul cData13682 cData13690)

def cData13696 : TypedTerm cData13644 cData4 :=
  (.mul cData13684 cData13692)

def cData13697 : TypedTerm cData13644 cData4 :=
  (.add cData13695 cData13696)

def cData13698 : TypedTerm cData13644 cData5 :=
  (.pair cData13694 cData13697)

def cData13699 : TypedTerm cData13644 cData4 :=
  (.app cData13688 cData13698)

def cData13700 : TypedTerm cData13575 cData6 :=
  (.lam cData13699)

def cData13701 : TypedTerm cData12786 cData7 :=
  (.lam cData13700)

def cData13702 : TypedFormula cData12786 :=
  (.eq cData13643 cData13701)

def cData13703 : TypedTerm cData12786 cData12 :=
  (.snd cData13642)

def cData13704 : TypedTerm cData12786 cData7 :=
  (.fst cData13703)

def cData13705 : TypedFormula cData12786 :=
  (.eq cData13704 cData13643)

def cData13706 : TypedTerm cData12786 cData11 :=
  (.snd cData13703)

def cData13707 : TypedTerm cData12786 cData4 :=
  (.fst cData13706)

def cData13708 : TypedFormula cData12786 :=
  (.eq cData13707 cData13639)

def cData13709 : TypedTerm cData12786 cData10 :=
  (.snd cData13706)

def cData13710 : TypedTerm cData12786 cData5 :=
  (.fst cData13709)

def cData13711 : TypedTerm cData12786 cData4 :=
  (.star cData13626)

def cData13712 : TypedTerm cData12786 cData4 :=
  (.mul cData13623 cData13711)

def cData13713 : TypedTerm cData12786 cData4 :=
  (.mul cData13626 cData13624)

def cData13714 : TypedTerm cData12786 cData4 :=
  (.neg cData13713)

def cData13715 : TypedTerm cData12786 cData4 :=
  (.add cData13712 cData13714)

def cData13716 : TypedTerm cData12786 cData4 :=
  (.star cData13630)

def cData13717 : TypedTerm cData12786 cData4 :=
  (.mul cData13628 cData13716)

def cData13718 : TypedTerm cData12786 cData4 :=
  (.mul cData13630 cData13629)

def cData13719 : TypedTerm cData12786 cData4 :=
  (.neg cData13718)

def cData13720 : TypedTerm cData12786 cData4 :=
  (.add cData13717 cData13719)

def cData13721 : TypedTerm cData12786 cData4 :=
  (.add cData13715 cData13720)

def cData13722 : TypedTerm cData12786 cData4 :=
  (.add cData13715 cData13721)

def cData13723 : TypedTerm cData12786 cData4 :=
  (.mul cData13722 cData13623)

def cData13724 : TypedTerm cData12786 cData4 :=
  (.mul cData13623 cData13716)

def cData13725 : TypedTerm cData12786 cData4 :=
  (.mul cData13626 cData13629)

def cData13726 : TypedTerm cData12786 cData4 :=
  (.neg cData13725)

def cData13727 : TypedTerm cData12786 cData4 :=
  (.add cData13724 cData13726)

def cData13728 : TypedTerm cData12786 cData4 :=
  (.mul cData13727 cData13628)

def cData13729 : TypedTerm cData12786 cData4 :=
  (.add cData13723 cData13728)

def cData13730 : TypedTerm cData12786 cData4 :=
  (.mul cData13628 cData13711)

def cData13731 : TypedTerm cData12786 cData4 :=
  (.mul cData13630 cData13624)

def cData13732 : TypedTerm cData12786 cData4 :=
  (.neg cData13731)

def cData13733 : TypedTerm cData12786 cData4 :=
  (.add cData13730 cData13732)

def cData13734 : TypedTerm cData12786 cData4 :=
  (.mul cData13733 cData13623)

def cData13735 : TypedTerm cData12786 cData4 :=
  (.add cData13720 cData13721)

def cData13736 : TypedTerm cData12786 cData4 :=
  (.mul cData13735 cData13628)

def cData13737 : TypedTerm cData12786 cData4 :=
  (.add cData13734 cData13736)

def cData13738 : TypedTerm cData12786 cData5 :=
  (.pair cData13729 cData13737)

def cData13739 : TypedFormula cData12786 :=
  (.eq cData13710 cData13738)

def cData13740 : List Ty :=
  [cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13741 : List Ty :=
  [cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13742 : TypedTerm cData13741 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData13743 : TypedTerm cData13741 cData11 :=
  (.snd cData13742)

def cData13744 : TypedTerm cData13741 cData10 :=
  (.snd cData13743)

def cData13745 : TypedTerm cData13741 cData9 :=
  (.snd cData13744)

def cData13746 : TypedTerm cData13741 cData8 :=
  (.bound (.succ .zero))

def cData13747 : TypedTerm cData13741 cData6 :=
  (.app cData13745 cData13746)

def cData13748 : List Ty :=
  [cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13749 : TypedTerm cData13748 cData16 :=
  (.bound (.succ .zero))

def cData13750 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13751 : TypedTerm cData13750 cData15 :=
  (.bound .zero)

def cData13752 : TypedTerm cData13750 cData4 :=
  (.fst cData13751)

def cData13753 : TypedTerm cData13750 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData13754 : TypedTerm cData13750 cData4 :=
  .one

def cData13755 : TypedTerm cData13750 cData5 :=
  (.bound (.succ .zero))

def cData13756 : TypedTerm cData13750 cData4 :=
  (.fst cData13755)

def cData13757 : TypedTerm cData13750 cData5 :=
  (.snd cData13751)

def cData13758 : TypedTerm cData13750 cData4 :=
  (.fst cData13757)

def cData13759 : TypedTerm cData13750 cData4 :=
  (.star cData13758)

def cData13760 : TypedTerm cData13750 cData4 :=
  (.mul cData13756 cData13759)

def cData13761 : TypedTerm cData13750 cData4 :=
  (.snd cData13755)

def cData13762 : TypedTerm cData13750 cData4 :=
  (.snd cData13757)

def cData13763 : TypedTerm cData13750 cData4 :=
  (.star cData13762)

def cData13764 : TypedTerm cData13750 cData4 :=
  (.mul cData13761 cData13763)

def cData13765 : TypedTerm cData13750 cData4 :=
  (.add cData13760 cData13764)

def cData13766 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData13765)

def cData13767 : TypedTerm cData13750 cData4 :=
  (.mul cData13766 cData13766)

def cData13768 : TypedTerm cData13750 cData4 :=
  (.mul cData13767 cData13766)

def cData13769 : TypedTerm cData13750 cData4 :=
  (.neg cData13765)

def cData13770 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData13769)

def cData13771 : TypedTerm cData13750 cData4 :=
  (.mul cData13770 cData13770)

def cData13772 : TypedTerm cData13750 cData4 :=
  (.mul cData13771 cData13770)

def cData13773 : TypedTerm cData13750 cData4 :=
  (.inv cData13772)

def cData13774 : TypedTerm cData13750 cData4 :=
  (.ite cData13753 cData13768 cData13773)

def cData13775 : TypedTerm cData13750 cData4 :=
  (.mul cData13752 cData13774)

def cData13776 : TypedTerm cData13748 cData4 :=
  (.sum cData13749 cData13775)

def cData13777 : TypedTerm cData13741 cData6 :=
  (.lam cData13776)

def cData13778 : TypedFormula cData13741 :=
  (.eq cData13747 cData13777)

def cData13779 : TypedTerm cData13741 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData13780 : TypedTerm cData13741 cData12 :=
  (.snd cData13779)

def cData13781 : TypedTerm cData13741 cData11 :=
  (.snd cData13780)

def cData13782 : TypedTerm cData13741 cData10 :=
  (.snd cData13781)

def cData13783 : TypedTerm cData13741 cData9 :=
  (.snd cData13782)

def cData13784 : TypedTerm cData13741 cData6 :=
  (.app cData13783 cData13746)

def cData13785 : TypedTerm cData13750 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData13786 : TypedTerm cData13750 cData11 :=
  (.snd cData13785)

def cData13787 : TypedTerm cData13750 cData10 :=
  (.snd cData13786)

def cData13788 : TypedTerm cData13750 cData5 :=
  (.fst cData13787)

def cData13789 : TypedTerm cData13750 cData4 :=
  (.fst cData13788)

def cData13790 : TypedTerm cData13750 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13791 : TypedTerm cData13750 cData4 :=
  (.fst cData13790)

def cData13792 : TypedTerm cData13750 cData4 :=
  (.star cData13791)

def cData13793 : TypedTerm cData13750 cData4 :=
  (.mul cData13789 cData13792)

def cData13794 : TypedTerm cData13750 cData4 :=
  (.star cData13789)

def cData13795 : TypedTerm cData13750 cData4 :=
  (.mul cData13791 cData13794)

def cData13796 : TypedTerm cData13750 cData4 :=
  (.neg cData13795)

def cData13797 : TypedTerm cData13750 cData4 :=
  (.add cData13793 cData13796)

def cData13798 : TypedTerm cData13750 cData4 :=
  (.snd cData13788)

def cData13799 : TypedTerm cData13750 cData4 :=
  (.snd cData13790)

def cData13800 : TypedTerm cData13750 cData4 :=
  (.star cData13799)

def cData13801 : TypedTerm cData13750 cData4 :=
  (.mul cData13798 cData13800)

def cData13802 : TypedTerm cData13750 cData4 :=
  (.star cData13798)

def cData13803 : TypedTerm cData13750 cData4 :=
  (.mul cData13799 cData13802)

def cData13804 : TypedTerm cData13750 cData4 :=
  (.neg cData13803)

def cData13805 : TypedTerm cData13750 cData4 :=
  (.add cData13801 cData13804)

def cData13806 : TypedTerm cData13750 cData4 :=
  (.add cData13797 cData13805)

def cData13807 : TypedTerm cData13750 cData4 :=
  (.add cData13797 cData13806)

def cData13808 : TypedTerm cData13750 cData4 :=
  (.mul cData13807 cData13758)

def cData13809 : TypedTerm cData13750 cData4 :=
  (.mul cData13789 cData13800)

def cData13810 : TypedTerm cData13750 cData4 :=
  (.mul cData13791 cData13802)

def cData13811 : TypedTerm cData13750 cData4 :=
  (.neg cData13810)

def cData13812 : TypedTerm cData13750 cData4 :=
  (.add cData13809 cData13811)

def cData13813 : TypedTerm cData13750 cData4 :=
  (.mul cData13812 cData13762)

def cData13814 : TypedTerm cData13750 cData4 :=
  (.add cData13808 cData13813)

def cData13815 : TypedTerm cData13750 cData4 :=
  (.mul cData13798 cData13792)

def cData13816 : TypedTerm cData13750 cData4 :=
  (.mul cData13799 cData13794)

def cData13817 : TypedTerm cData13750 cData4 :=
  (.neg cData13816)

def cData13818 : TypedTerm cData13750 cData4 :=
  (.add cData13815 cData13817)

def cData13819 : TypedTerm cData13750 cData4 :=
  (.mul cData13818 cData13758)

def cData13820 : TypedTerm cData13750 cData4 :=
  (.add cData13805 cData13806)

def cData13821 : TypedTerm cData13750 cData4 :=
  (.mul cData13820 cData13762)

def cData13822 : TypedTerm cData13750 cData4 :=
  (.add cData13819 cData13821)

def cData13823 : TypedTerm cData13750 cData5 :=
  (.pair cData13814 cData13822)

def cData13824 : TypedTerm cData13750 cData4 :=
  (.fst cData13823)

def cData13825 : TypedTerm cData13750 cData4 :=
  (.star cData13824)

def cData13826 : TypedTerm cData13750 cData4 :=
  (.mul cData13756 cData13825)

def cData13827 : TypedTerm cData13750 cData4 :=
  (.snd cData13823)

def cData13828 : TypedTerm cData13750 cData4 :=
  (.star cData13827)

def cData13829 : TypedTerm cData13750 cData4 :=
  (.mul cData13761 cData13828)

def cData13830 : TypedTerm cData13750 cData4 :=
  (.add cData13826 cData13829)

def cData13831 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData13830)

def cData13832 : TypedTerm cData13750 cData4 :=
  (.mul cData13831 cData13831)

def cData13833 : TypedTerm cData13750 cData4 :=
  (.mul cData13832 cData13831)

def cData13834 : TypedTerm cData13750 cData4 :=
  (.neg cData13830)

def cData13835 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData13834)

def cData13836 : TypedTerm cData13750 cData4 :=
  (.mul cData13835 cData13835)

def cData13837 : TypedTerm cData13750 cData4 :=
  (.mul cData13836 cData13835)

def cData13838 : TypedTerm cData13750 cData4 :=
  (.inv cData13837)

def cData13839 : TypedTerm cData13750 cData4 :=
  (.ite cData13753 cData13833 cData13838)

def cData13840 : TypedTerm cData13750 cData4 :=
  (.mul cData13752 cData13839)

def cData13841 : TypedTerm cData13748 cData4 :=
  (.sum cData13749 cData13840)

def cData13842 : TypedTerm cData13741 cData6 :=
  (.lam cData13841)

def cData13843 : TypedFormula cData13741 :=
  (.eq cData13784 cData13842)

def cData13844 : TypedFormula cData13741 :=
  (.imp cData13778 cData13843)

def cData13845 : TypedFormula cData13740 :=
  (.all cData16 cData13844)

def cData13846 : TypedFormula cData12786 :=
  (.all cData8 cData13845)

def cData13847 : TypedFormula cData12786 :=
  (.conj cData13739 cData13846)

def cData13848 : TypedFormula cData12786 :=
  (.conj cData13708 cData13847)

def cData13849 : TypedFormula cData12786 :=
  (.conj cData13705 cData13848)

def cData13850 : TypedFormula cData12786 :=
  (.conj cData13702 cData13849)

def cData13851 : TypedFormula cData12786 :=
  (.conj cData13641 cData13850)

def cData13852 : TypedFormula cData12785 :=
  (.ex cData5 cData13851)

def cData13853 : TypedFormula cData12785 :=
  (.conj cData13618 cData13852)

def cData13854 : TypedFormula cData12785 :=
  (.conj cData13572 cData13853)

def cData13855 : TypedTerm cData12785 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData13856 : TypedTerm cData12785 cData4 :=
  (.fst cData13855)

def cData13857 : TypedTerm cData12785 cData4 :=
  (.mul cData13610 cData13856)

def cData13858 : TypedTerm cData12785 cData4 :=
  (.snd cData13855)

def cData13859 : TypedTerm cData12785 cData4 :=
  (.mul cData13613 cData13858)

def cData13860 : TypedTerm cData12785 cData4 :=
  (.add cData13857 cData13859)

def cData13861 : TypedTerm cData12785 cData4 :=
  .zero

def cData13862 : TypedFormula cData12785 :=
  (.eq cData13860 cData13861)

def cData13863 : TypedTerm cData12785 cData4 :=
  (.mul cData13609 cData13858)

def cData13864 : TypedTerm cData12785 cData4 :=
  (.mul cData13612 cData13856)

def cData13865 : TypedTerm cData12785 cData4 :=
  (.neg cData13864)

def cData13866 : TypedTerm cData12785 cData4 :=
  (.add cData13863 cData13865)

def cData13867 : TypedFormula cData12785 :=
  (.eq cData13866 cData13602)

def cData13868 : TypedFormula cData12785 :=
  (.conj cData13862 cData13867)

def cData13869 : TypedTerm cData12786 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13870 : TypedFormula cData12786 :=
  (.eq cData13625 cData13869)

def cData13871 : TypedFormula cData12786 :=
  (.imp cData13641 cData13870)

def cData13872 : TypedFormula cData12785 :=
  (.all cData5 cData13871)

def cData13873 : TypedFormula cData12785 :=
  (.conj cData13868 cData13872)

def cData13874 : TypedTerm cData13532 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData13875 : TypedTerm cData13532 cData11 :=
  (.snd cData13874)

def cData13876 : TypedTerm cData13532 cData10 :=
  (.snd cData13875)

def cData13877 : TypedTerm cData13532 cData9 :=
  (.snd cData13876)

def cData13878 : TypedTerm cData13532 cData6 :=
  (.app cData13877 cData13538)

def cData13879 : TypedFormula cData13532 :=
  (.eq cData13878 cData13569)

def cData13880 : TypedFormula cData13531 :=
  (.ex cData16 cData13879)

def cData13881 : TypedFormula cData12785 :=
  (.all cData8 cData13880)

def cData13882 : TypedFormula cData12785 :=
  (.conj cData13881 cData13618)

def cData13883 : List (TypedFormula cData12785) :=
  [cData13854, cData13873, cData13882]

def cData13884 : TypedFormula cData13741 :=
  (.eq cData13784 cData13777)

def cData13885 : TypedFormula cData13740 :=
  (.ex cData16 cData13884)

def cData13886 : TypedFormula cData12786 :=
  (.all cData8 cData13885)

def cData13887 : TypedTerm cData12786 cData7 :=
  (.fst cData13619)

def cData13888 : TypedTerm cData13644 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData13889 : TypedTerm cData13644 cData4 :=
  .one

def cData13890 : TypedTerm cData13644 cData4 :=
  (.star cData13690)

def cData13891 : TypedTerm cData13644 cData4 :=
  (.mul cData13670 cData13890)

def cData13892 : TypedTerm cData13644 cData4 :=
  (.star cData13692)

def cData13893 : TypedTerm cData13644 cData4 :=
  (.mul cData13676 cData13892)

def cData13894 : TypedTerm cData13644 cData4 :=
  (.add cData13891 cData13893)

def cData13895 : TypedTerm cData13644 cData4 :=
  (.add cData13889 cData13894)

def cData13896 : TypedTerm cData13644 cData4 :=
  (.mul cData13895 cData13895)

def cData13897 : TypedTerm cData13644 cData4 :=
  (.mul cData13896 cData13895)

def cData13898 : TypedTerm cData13644 cData4 :=
  (.neg cData13894)

def cData13899 : TypedTerm cData13644 cData4 :=
  (.add cData13889 cData13898)

def cData13900 : TypedTerm cData13644 cData4 :=
  (.mul cData13899 cData13899)

def cData13901 : TypedTerm cData13644 cData4 :=
  (.mul cData13900 cData13899)

def cData13902 : TypedTerm cData13644 cData4 :=
  (.inv cData13901)

def cData13903 : TypedTerm cData13644 cData4 :=
  (.ite cData13888 cData13897 cData13902)

def cData13904 : TypedTerm cData13575 cData6 :=
  (.lam cData13903)

def cData13905 : TypedTerm cData12786 cData7 :=
  (.lam cData13904)

def cData13906 : TypedFormula cData12786 :=
  (.eq cData13887 cData13905)

def cData13907 : TypedTerm cData12786 cData4 :=
  (.star cData13639)

def cData13908 : TypedTerm cData12786 cData4 :=
  (.mul cData13907 cData13639)

def cData13909 : TypedTerm cData12786 cData4 :=
  .one

def cData13910 : TypedFormula cData12786 :=
  (.eq cData13908 cData13909)

def cData13911 : TypedTerm cData12786 cData4 :=
  (.mul cData13624 cData13623)

def cData13912 : TypedTerm cData12786 cData4 :=
  (.mul cData13629 cData13628)

def cData13913 : TypedTerm cData12786 cData4 :=
  (.add cData13911 cData13912)

def cData13914 : TypedFormula cData12786 :=
  (.eq cData13913 cData13909)

def cData13915 : TypedFormula cData12786 :=
  (.conj cData13910 cData13914)

def cData13916 : TypedFormula cData12786 :=
  (.conj cData13906 cData13915)

def cData13917 : TypedTerm cData13575 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData13918 : TypedTerm cData13575 cData11 :=
  (.snd cData13917)

def cData13919 : TypedTerm cData13575 cData10 :=
  (.snd cData13918)

def cData13920 : TypedTerm cData13575 cData5 :=
  (.fst cData13919)

def cData13921 : TypedTerm cData13575 cData4 :=
  (.fst cData13920)

def cData13922 : TypedTerm cData13575 cData4 :=
  (.star cData13921)

def cData13923 : TypedTerm cData13575 cData4 :=
  (.mul cData13922 cData13581)

def cData13924 : TypedTerm cData13575 cData4 :=
  (.snd cData13920)

def cData13925 : TypedTerm cData13575 cData4 :=
  (.star cData13924)

def cData13926 : TypedTerm cData13575 cData4 :=
  (.mul cData13925 cData13585)

def cData13927 : TypedTerm cData13575 cData4 :=
  (.add cData13923 cData13926)

def cData13928 : TypedTerm cData13575 cData4 :=
  .zero

def cData13929 : TypedFormula cData13575 :=
  (.eq cData13927 cData13928)

def cData13930 : TypedTerm cData13575 cData4 :=
  (.mul cData13921 cData13585)

def cData13931 : TypedTerm cData13575 cData4 :=
  (.mul cData13924 cData13581)

def cData13932 : TypedTerm cData13575 cData4 :=
  (.neg cData13931)

def cData13933 : TypedTerm cData13575 cData4 :=
  (.add cData13930 cData13932)

def cData13934 : TypedTerm cData13575 cData4 :=
  (.fst cData13918)

def cData13935 : TypedFormula cData13575 :=
  (.eq cData13933 cData13934)

def cData13936 : TypedFormula cData13575 :=
  (.conj cData13929 cData13935)

def cData13937 : TypedTerm cData13575 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData13938 : TypedTerm cData13575 cData7 :=
  (.fst cData13937)

def cData13939 : List Ty :=
  [cData5, cData5, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData13940 : TypedTerm cData13939 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData13941 : TypedTerm cData13939 cData7 :=
  (.fst cData13940)

def cData13942 : TypedTerm cData13939 cData11 :=
  (.snd cData13940)

def cData13943 : TypedTerm cData13939 cData10 :=
  (.snd cData13942)

def cData13944 : TypedTerm cData13939 cData5 :=
  (.fst cData13943)

def cData13945 : TypedTerm cData13939 cData4 :=
  (.fst cData13944)

def cData13946 : TypedTerm cData13939 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData13947 : TypedTerm cData13939 cData4 :=
  (.fst cData13946)

def cData13948 : TypedTerm cData13939 cData4 :=
  (.star cData13947)

def cData13949 : TypedTerm cData13939 cData4 :=
  (.mul cData13945 cData13948)

def cData13950 : TypedTerm cData13939 cData4 :=
  (.star cData13945)

def cData13951 : TypedTerm cData13939 cData4 :=
  (.mul cData13947 cData13950)

def cData13952 : TypedTerm cData13939 cData4 :=
  (.neg cData13951)

def cData13953 : TypedTerm cData13939 cData4 :=
  (.add cData13949 cData13952)

def cData13954 : TypedTerm cData13939 cData4 :=
  (.snd cData13944)

def cData13955 : TypedTerm cData13939 cData4 :=
  (.snd cData13946)

def cData13956 : TypedTerm cData13939 cData4 :=
  (.star cData13955)

def cData13957 : TypedTerm cData13939 cData4 :=
  (.mul cData13954 cData13956)

def cData13958 : TypedTerm cData13939 cData4 :=
  (.star cData13954)

def cData13959 : TypedTerm cData13939 cData4 :=
  (.mul cData13955 cData13958)

def cData13960 : TypedTerm cData13939 cData4 :=
  (.neg cData13959)

def cData13961 : TypedTerm cData13939 cData4 :=
  (.add cData13957 cData13960)

def cData13962 : TypedTerm cData13939 cData4 :=
  (.add cData13953 cData13961)

def cData13963 : TypedTerm cData13939 cData4 :=
  (.add cData13953 cData13962)

def cData13964 : TypedTerm cData13939 cData5 :=
  (.bound (.succ .zero))

def cData13965 : TypedTerm cData13939 cData4 :=
  (.fst cData13964)

def cData13966 : TypedTerm cData13939 cData4 :=
  (.mul cData13963 cData13965)

def cData13967 : TypedTerm cData13939 cData4 :=
  (.mul cData13945 cData13956)

def cData13968 : TypedTerm cData13939 cData4 :=
  (.mul cData13947 cData13958)

def cData13969 : TypedTerm cData13939 cData4 :=
  (.neg cData13968)

def cData13970 : TypedTerm cData13939 cData4 :=
  (.add cData13967 cData13969)

def cData13971 : TypedTerm cData13939 cData4 :=
  (.snd cData13964)

def cData13972 : TypedTerm cData13939 cData4 :=
  (.mul cData13970 cData13971)

def cData13973 : TypedTerm cData13939 cData4 :=
  (.add cData13966 cData13972)

def cData13974 : TypedTerm cData13939 cData4 :=
  (.mul cData13954 cData13948)

def cData13975 : TypedTerm cData13939 cData4 :=
  (.mul cData13955 cData13950)

def cData13976 : TypedTerm cData13939 cData4 :=
  (.neg cData13975)

def cData13977 : TypedTerm cData13939 cData4 :=
  (.add cData13974 cData13976)

def cData13978 : TypedTerm cData13939 cData4 :=
  (.mul cData13977 cData13965)

def cData13979 : TypedTerm cData13939 cData4 :=
  (.add cData13961 cData13962)

def cData13980 : TypedTerm cData13939 cData4 :=
  (.mul cData13979 cData13971)

def cData13981 : TypedTerm cData13939 cData4 :=
  (.add cData13978 cData13980)

def cData13982 : TypedTerm cData13939 cData5 :=
  (.pair cData13973 cData13981)

def cData13983 : TypedTerm cData13939 cData6 :=
  (.app cData13941 cData13982)

def cData13984 : TypedTerm cData13939 cData5 :=
  (.bound .zero)

def cData13985 : TypedTerm cData13939 cData4 :=
  (.fst cData13984)

def cData13986 : TypedTerm cData13939 cData4 :=
  (.mul cData13963 cData13985)

def cData13987 : TypedTerm cData13939 cData4 :=
  (.snd cData13984)

def cData13988 : TypedTerm cData13939 cData4 :=
  (.mul cData13970 cData13987)

def cData13989 : TypedTerm cData13939 cData4 :=
  (.add cData13986 cData13988)

def cData13990 : TypedTerm cData13939 cData4 :=
  (.mul cData13977 cData13985)

def cData13991 : TypedTerm cData13939 cData4 :=
  (.mul cData13979 cData13987)

def cData13992 : TypedTerm cData13939 cData4 :=
  (.add cData13990 cData13991)

def cData13993 : TypedTerm cData13939 cData5 :=
  (.pair cData13989 cData13992)

def cData13994 : TypedTerm cData13939 cData4 :=
  (.app cData13983 cData13993)

def cData13995 : TypedTerm cData13644 cData6 :=
  (.lam cData13994)

def cData13996 : TypedTerm cData13575 cData7 :=
  (.lam cData13995)

def cData13997 : TypedFormula cData13575 :=
  (.eq cData13938 cData13996)

def cData13998 : TypedTerm cData13575 cData12 :=
  (.snd cData13937)

def cData13999 : TypedTerm cData13575 cData7 :=
  (.fst cData13998)

def cData14000 : TypedFormula cData13575 :=
  (.eq cData13999 cData13938)

def cData14001 : TypedTerm cData13575 cData11 :=
  (.snd cData13998)

def cData14002 : TypedTerm cData13575 cData4 :=
  (.fst cData14001)

def cData14003 : TypedFormula cData13575 :=
  (.eq cData14002 cData13934)

def cData14004 : TypedTerm cData13575 cData10 :=
  (.snd cData14001)

def cData14005 : TypedTerm cData13575 cData5 :=
  (.fst cData14004)

def cData14006 : TypedTerm cData13575 cData4 :=
  (.mul cData13921 cData13582)

def cData14007 : TypedTerm cData13575 cData4 :=
  (.mul cData13581 cData13922)

def cData14008 : TypedTerm cData13575 cData4 :=
  (.neg cData14007)

def cData14009 : TypedTerm cData13575 cData4 :=
  (.add cData14006 cData14008)

def cData14010 : TypedTerm cData13575 cData4 :=
  (.mul cData13924 cData13586)

def cData14011 : TypedTerm cData13575 cData4 :=
  (.mul cData13585 cData13925)

def cData14012 : TypedTerm cData13575 cData4 :=
  (.neg cData14011)

def cData14013 : TypedTerm cData13575 cData4 :=
  (.add cData14010 cData14012)

def cData14014 : TypedTerm cData13575 cData4 :=
  (.add cData14009 cData14013)

def cData14015 : TypedTerm cData13575 cData4 :=
  (.add cData14009 cData14014)

def cData14016 : TypedTerm cData13575 cData4 :=
  (.mul cData14015 cData13921)

def cData14017 : TypedTerm cData13575 cData4 :=
  (.mul cData13921 cData13586)

def cData14018 : TypedTerm cData13575 cData4 :=
  (.mul cData13581 cData13925)

def cData14019 : TypedTerm cData13575 cData4 :=
  (.neg cData14018)

def cData14020 : TypedTerm cData13575 cData4 :=
  (.add cData14017 cData14019)

def cData14021 : TypedTerm cData13575 cData4 :=
  (.mul cData14020 cData13924)

def cData14022 : TypedTerm cData13575 cData4 :=
  (.add cData14016 cData14021)

def cData14023 : TypedTerm cData13575 cData4 :=
  (.mul cData13924 cData13582)

def cData14024 : TypedTerm cData13575 cData4 :=
  (.mul cData13585 cData13922)

def cData14025 : TypedTerm cData13575 cData4 :=
  (.neg cData14024)

def cData14026 : TypedTerm cData13575 cData4 :=
  (.add cData14023 cData14025)

def cData14027 : TypedTerm cData13575 cData4 :=
  (.mul cData14026 cData13921)

def cData14028 : TypedTerm cData13575 cData4 :=
  (.add cData14013 cData14014)

def cData14029 : TypedTerm cData13575 cData4 :=
  (.mul cData14028 cData13924)

def cData14030 : TypedTerm cData13575 cData4 :=
  (.add cData14027 cData14029)

def cData14031 : TypedTerm cData13575 cData5 :=
  (.pair cData14022 cData14030)

def cData14032 : TypedFormula cData13575 :=
  (.eq cData14005 cData14031)

def cData14033 : List Ty :=
  [cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14034 : List Ty :=
  [cData16, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14035 : TypedTerm cData14034 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData14036 : TypedTerm cData14034 cData11 :=
  (.snd cData14035)

def cData14037 : TypedTerm cData14034 cData10 :=
  (.snd cData14036)

def cData14038 : TypedTerm cData14034 cData9 :=
  (.snd cData14037)

def cData14039 : TypedTerm cData14034 cData8 :=
  (.bound (.succ .zero))

def cData14040 : TypedTerm cData14034 cData6 :=
  (.app cData14038 cData14039)

def cData14041 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14042 : TypedTerm cData14041 cData16 :=
  (.bound (.succ .zero))

def cData14043 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14044 : TypedTerm cData14043 cData15 :=
  (.bound .zero)

def cData14045 : TypedTerm cData14043 cData4 :=
  (.fst cData14044)

def cData14046 : TypedTerm cData14043 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData14047 : TypedTerm cData14043 cData4 :=
  .one

def cData14048 : TypedTerm cData14043 cData5 :=
  (.bound (.succ .zero))

def cData14049 : TypedTerm cData14043 cData4 :=
  (.fst cData14048)

def cData14050 : TypedTerm cData14043 cData5 :=
  (.snd cData14044)

def cData14051 : TypedTerm cData14043 cData4 :=
  (.fst cData14050)

def cData14052 : TypedTerm cData14043 cData4 :=
  (.star cData14051)

def cData14053 : TypedTerm cData14043 cData4 :=
  (.mul cData14049 cData14052)

def cData14054 : TypedTerm cData14043 cData4 :=
  (.snd cData14048)

def cData14055 : TypedTerm cData14043 cData4 :=
  (.snd cData14050)

def cData14056 : TypedTerm cData14043 cData4 :=
  (.star cData14055)

def cData14057 : TypedTerm cData14043 cData4 :=
  (.mul cData14054 cData14056)

def cData14058 : TypedTerm cData14043 cData4 :=
  (.add cData14053 cData14057)

def cData14059 : TypedTerm cData14043 cData4 :=
  (.add cData14047 cData14058)

def cData14060 : TypedTerm cData14043 cData4 :=
  (.mul cData14059 cData14059)

def cData14061 : TypedTerm cData14043 cData4 :=
  (.mul cData14060 cData14059)

def cData14062 : TypedTerm cData14043 cData4 :=
  (.neg cData14058)

def cData14063 : TypedTerm cData14043 cData4 :=
  (.add cData14047 cData14062)

def cData14064 : TypedTerm cData14043 cData4 :=
  (.mul cData14063 cData14063)

def cData14065 : TypedTerm cData14043 cData4 :=
  (.mul cData14064 cData14063)

def cData14066 : TypedTerm cData14043 cData4 :=
  (.inv cData14065)

def cData14067 : TypedTerm cData14043 cData4 :=
  (.ite cData14046 cData14061 cData14066)

def cData14068 : TypedTerm cData14043 cData4 :=
  (.mul cData14045 cData14067)

def cData14069 : TypedTerm cData14041 cData4 :=
  (.sum cData14042 cData14068)

def cData14070 : TypedTerm cData14034 cData6 :=
  (.lam cData14069)

def cData14071 : TypedFormula cData14034 :=
  (.eq cData14040 cData14070)

def cData14072 : TypedTerm cData14034 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData14073 : TypedTerm cData14034 cData12 :=
  (.snd cData14072)

def cData14074 : TypedTerm cData14034 cData11 :=
  (.snd cData14073)

def cData14075 : TypedTerm cData14034 cData10 :=
  (.snd cData14074)

def cData14076 : TypedTerm cData14034 cData9 :=
  (.snd cData14075)

def cData14077 : TypedTerm cData14034 cData6 :=
  (.app cData14076 cData14039)

def cData14078 : TypedTerm cData14043 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData14079 : TypedTerm cData14043 cData11 :=
  (.snd cData14078)

def cData14080 : TypedTerm cData14043 cData10 :=
  (.snd cData14079)

def cData14081 : TypedTerm cData14043 cData5 :=
  (.fst cData14080)

def cData14082 : TypedTerm cData14043 cData4 :=
  (.fst cData14081)

def cData14083 : TypedTerm cData14043 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData14084 : TypedTerm cData14043 cData4 :=
  (.fst cData14083)

def cData14085 : TypedTerm cData14043 cData4 :=
  (.star cData14084)

def cData14086 : TypedTerm cData14043 cData4 :=
  (.mul cData14082 cData14085)

def cData14087 : TypedTerm cData14043 cData4 :=
  (.star cData14082)

def cData14088 : TypedTerm cData14043 cData4 :=
  (.mul cData14084 cData14087)

def cData14089 : TypedTerm cData14043 cData4 :=
  (.neg cData14088)

def cData14090 : TypedTerm cData14043 cData4 :=
  (.add cData14086 cData14089)

def cData14091 : TypedTerm cData14043 cData4 :=
  (.snd cData14081)

def cData14092 : TypedTerm cData14043 cData4 :=
  (.snd cData14083)

def cData14093 : TypedTerm cData14043 cData4 :=
  (.star cData14092)

def cData14094 : TypedTerm cData14043 cData4 :=
  (.mul cData14091 cData14093)

def cData14095 : TypedTerm cData14043 cData4 :=
  (.star cData14091)

def cData14096 : TypedTerm cData14043 cData4 :=
  (.mul cData14092 cData14095)

def cData14097 : TypedTerm cData14043 cData4 :=
  (.neg cData14096)

def cData14098 : TypedTerm cData14043 cData4 :=
  (.add cData14094 cData14097)

def cData14099 : TypedTerm cData14043 cData4 :=
  (.add cData14090 cData14098)

def cData14100 : TypedTerm cData14043 cData4 :=
  (.add cData14090 cData14099)

def cData14101 : TypedTerm cData14043 cData4 :=
  (.mul cData14100 cData14051)

def cData14102 : TypedTerm cData14043 cData4 :=
  (.mul cData14082 cData14093)

def cData14103 : TypedTerm cData14043 cData4 :=
  (.mul cData14084 cData14095)

def cData14104 : TypedTerm cData14043 cData4 :=
  (.neg cData14103)

def cData14105 : TypedTerm cData14043 cData4 :=
  (.add cData14102 cData14104)

def cData14106 : TypedTerm cData14043 cData4 :=
  (.mul cData14105 cData14055)

def cData14107 : TypedTerm cData14043 cData4 :=
  (.add cData14101 cData14106)

def cData14108 : TypedTerm cData14043 cData4 :=
  (.mul cData14091 cData14085)

def cData14109 : TypedTerm cData14043 cData4 :=
  (.mul cData14092 cData14087)

def cData14110 : TypedTerm cData14043 cData4 :=
  (.neg cData14109)

def cData14111 : TypedTerm cData14043 cData4 :=
  (.add cData14108 cData14110)

def cData14112 : TypedTerm cData14043 cData4 :=
  (.mul cData14111 cData14051)

def cData14113 : TypedTerm cData14043 cData4 :=
  (.add cData14098 cData14099)

def cData14114 : TypedTerm cData14043 cData4 :=
  (.mul cData14113 cData14055)

def cData14115 : TypedTerm cData14043 cData4 :=
  (.add cData14112 cData14114)

def cData14116 : TypedTerm cData14043 cData5 :=
  (.pair cData14107 cData14115)

def cData14117 : TypedTerm cData14043 cData4 :=
  (.fst cData14116)

def cData14118 : TypedTerm cData14043 cData4 :=
  (.star cData14117)

def cData14119 : TypedTerm cData14043 cData4 :=
  (.mul cData14049 cData14118)

def cData14120 : TypedTerm cData14043 cData4 :=
  (.snd cData14116)

def cData14121 : TypedTerm cData14043 cData4 :=
  (.star cData14120)

def cData14122 : TypedTerm cData14043 cData4 :=
  (.mul cData14054 cData14121)

def cData14123 : TypedTerm cData14043 cData4 :=
  (.add cData14119 cData14122)

def cData14124 : TypedTerm cData14043 cData4 :=
  (.add cData14047 cData14123)

def cData14125 : TypedTerm cData14043 cData4 :=
  (.mul cData14124 cData14124)

def cData14126 : TypedTerm cData14043 cData4 :=
  (.mul cData14125 cData14124)

def cData14127 : TypedTerm cData14043 cData4 :=
  (.neg cData14123)

def cData14128 : TypedTerm cData14043 cData4 :=
  (.add cData14047 cData14127)

def cData14129 : TypedTerm cData14043 cData4 :=
  (.mul cData14128 cData14128)

def cData14130 : TypedTerm cData14043 cData4 :=
  (.mul cData14129 cData14128)

def cData14131 : TypedTerm cData14043 cData4 :=
  (.inv cData14130)

def cData14132 : TypedTerm cData14043 cData4 :=
  (.ite cData14046 cData14126 cData14131)

def cData14133 : TypedTerm cData14043 cData4 :=
  (.mul cData14045 cData14132)

def cData14134 : TypedTerm cData14041 cData4 :=
  (.sum cData14042 cData14133)

def cData14135 : TypedTerm cData14034 cData6 :=
  (.lam cData14134)

def cData14136 : TypedFormula cData14034 :=
  (.eq cData14077 cData14135)

def cData14137 : TypedFormula cData14034 :=
  (.imp cData14071 cData14136)

def cData14138 : TypedFormula cData14033 :=
  (.all cData16 cData14137)

def cData14139 : TypedFormula cData13575 :=
  (.all cData8 cData14138)

def cData14140 : TypedFormula cData13575 :=
  (.conj cData14032 cData14139)

def cData14141 : TypedFormula cData13575 :=
  (.conj cData14003 cData14140)

def cData14142 : TypedFormula cData13575 :=
  (.conj cData14000 cData14141)

def cData14143 : TypedFormula cData13575 :=
  (.conj cData13997 cData14142)

def cData14144 : TypedFormula cData13575 :=
  (.conj cData13936 cData14143)

def cData14145 : TypedFormula cData12786 :=
  (.ex cData5 cData14144)

def cData14146 : TypedFormula cData12786 :=
  (.conj cData13916 cData14145)

def cData14147 : TypedFormula cData12786 :=
  (.conj cData13886 cData14146)

def cData14148 : TypedTerm cData12786 cData4 :=
  (.fst cData13869)

def cData14149 : TypedTerm cData12786 cData4 :=
  (.mul cData13624 cData14148)

def cData14150 : TypedTerm cData12786 cData4 :=
  (.snd cData13869)

def cData14151 : TypedTerm cData12786 cData4 :=
  (.mul cData13629 cData14150)

def cData14152 : TypedTerm cData12786 cData4 :=
  (.add cData14149 cData14151)

def cData14153 : TypedFormula cData12786 :=
  (.eq cData14152 cData13633)

def cData14154 : TypedTerm cData12786 cData4 :=
  (.mul cData13623 cData14150)

def cData14155 : TypedTerm cData12786 cData4 :=
  (.mul cData13628 cData14148)

def cData14156 : TypedTerm cData12786 cData4 :=
  (.neg cData14155)

def cData14157 : TypedTerm cData12786 cData4 :=
  (.add cData14154 cData14156)

def cData14158 : TypedFormula cData12786 :=
  (.eq cData14157 cData13639)

def cData14159 : TypedFormula cData12786 :=
  (.conj cData14153 cData14158)

def cData14160 : TypedTerm cData13575 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData14161 : TypedFormula cData13575 :=
  (.eq cData13580 cData14160)

def cData14162 : TypedFormula cData13575 :=
  (.imp cData13936 cData14161)

def cData14163 : TypedFormula cData12786 :=
  (.all cData5 cData14162)

def cData14164 : TypedFormula cData12786 :=
  (.conj cData14159 cData14163)

def cData14165 : TypedFormula cData13740 :=
  (.ex cData16 cData13778)

def cData14166 : TypedFormula cData12786 :=
  (.all cData8 cData14165)

def cData14167 : TypedFormula cData12786 :=
  (.conj cData14166 cData13916)

def cData14168 : List (TypedFormula cData12786) :=
  [cData14147, cData14164, cData14167]

def cData14169 : List Ty :=
  [cData8, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14170 : List Ty :=
  [cData16, cData8, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14171 : TypedTerm cData14170 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData14172 : TypedTerm cData14170 cData12 :=
  (.snd cData14171)

def cData14173 : TypedTerm cData14170 cData11 :=
  (.snd cData14172)

def cData14174 : TypedTerm cData14170 cData10 :=
  (.snd cData14173)

def cData14175 : TypedTerm cData14170 cData9 :=
  (.snd cData14174)

def cData14176 : TypedTerm cData14170 cData8 :=
  (.bound (.succ .zero))

def cData14177 : TypedTerm cData14170 cData6 :=
  (.app cData14175 cData14176)

def cData14178 : List Ty :=
  [cData5, cData16, cData8, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14179 : TypedTerm cData14178 cData16 :=
  (.bound (.succ .zero))

def cData14180 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14181 : TypedTerm cData14180 cData15 :=
  (.bound .zero)

def cData14182 : TypedTerm cData14180 cData4 :=
  (.fst cData14181)

def cData14183 : TypedTerm cData14180 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData14184 : TypedTerm cData14180 cData4 :=
  .one

def cData14185 : TypedTerm cData14180 cData5 :=
  (.bound (.succ .zero))

def cData14186 : TypedTerm cData14180 cData4 :=
  (.fst cData14185)

def cData14187 : TypedTerm cData14180 cData5 :=
  (.snd cData14181)

def cData14188 : TypedTerm cData14180 cData4 :=
  (.fst cData14187)

def cData14189 : TypedTerm cData14180 cData4 :=
  (.star cData14188)

def cData14190 : TypedTerm cData14180 cData4 :=
  (.mul cData14186 cData14189)

def cData14191 : TypedTerm cData14180 cData4 :=
  (.snd cData14185)

def cData14192 : TypedTerm cData14180 cData4 :=
  (.snd cData14187)

def cData14193 : TypedTerm cData14180 cData4 :=
  (.star cData14192)

def cData14194 : TypedTerm cData14180 cData4 :=
  (.mul cData14191 cData14193)

def cData14195 : TypedTerm cData14180 cData4 :=
  (.add cData14190 cData14194)

def cData14196 : TypedTerm cData14180 cData4 :=
  (.add cData14184 cData14195)

def cData14197 : TypedTerm cData14180 cData4 :=
  (.mul cData14196 cData14196)

def cData14198 : TypedTerm cData14180 cData4 :=
  (.mul cData14197 cData14196)

def cData14199 : TypedTerm cData14180 cData4 :=
  (.neg cData14195)

def cData14200 : TypedTerm cData14180 cData4 :=
  (.add cData14184 cData14199)

def cData14201 : TypedTerm cData14180 cData4 :=
  (.mul cData14200 cData14200)

def cData14202 : TypedTerm cData14180 cData4 :=
  (.mul cData14201 cData14200)

def cData14203 : TypedTerm cData14180 cData4 :=
  (.inv cData14202)

def cData14204 : TypedTerm cData14180 cData4 :=
  (.ite cData14183 cData14198 cData14203)

def cData14205 : TypedTerm cData14180 cData4 :=
  (.mul cData14182 cData14204)

def cData14206 : TypedTerm cData14178 cData4 :=
  (.sum cData14179 cData14205)

def cData14207 : TypedTerm cData14170 cData6 :=
  (.lam cData14206)

def cData14208 : TypedFormula cData14170 :=
  (.eq cData14177 cData14207)

def cData14209 : TypedFormula cData14169 :=
  (.ex cData16 cData14208)

def cData14210 : TypedFormula cData12787 :=
  (.all cData8 cData14209)

def cData14211 : TypedTerm cData12787 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData14212 : TypedTerm cData12787 cData7 :=
  (.fst cData14211)

def cData14213 : List Ty :=
  [cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14214 : List Ty :=
  [cData5, cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14215 : TypedTerm cData14214 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData14216 : TypedTerm cData14214 cData4 :=
  .one

def cData14217 : TypedTerm cData14214 cData5 :=
  (.bound (.succ .zero))

def cData14218 : TypedTerm cData14214 cData4 :=
  (.fst cData14217)

def cData14219 : TypedTerm cData14214 cData5 :=
  (.bound .zero)

def cData14220 : TypedTerm cData14214 cData4 :=
  (.fst cData14219)

def cData14221 : TypedTerm cData14214 cData4 :=
  (.star cData14220)

def cData14222 : TypedTerm cData14214 cData4 :=
  (.mul cData14218 cData14221)

def cData14223 : TypedTerm cData14214 cData4 :=
  (.snd cData14217)

def cData14224 : TypedTerm cData14214 cData4 :=
  (.snd cData14219)

def cData14225 : TypedTerm cData14214 cData4 :=
  (.star cData14224)

def cData14226 : TypedTerm cData14214 cData4 :=
  (.mul cData14223 cData14225)

def cData14227 : TypedTerm cData14214 cData4 :=
  (.add cData14222 cData14226)

def cData14228 : TypedTerm cData14214 cData4 :=
  (.add cData14216 cData14227)

def cData14229 : TypedTerm cData14214 cData4 :=
  (.mul cData14228 cData14228)

def cData14230 : TypedTerm cData14214 cData4 :=
  (.mul cData14229 cData14228)

def cData14231 : TypedTerm cData14214 cData4 :=
  (.neg cData14227)

def cData14232 : TypedTerm cData14214 cData4 :=
  (.add cData14216 cData14231)

def cData14233 : TypedTerm cData14214 cData4 :=
  (.mul cData14232 cData14232)

def cData14234 : TypedTerm cData14214 cData4 :=
  (.mul cData14233 cData14232)

def cData14235 : TypedTerm cData14214 cData4 :=
  (.inv cData14234)

def cData14236 : TypedTerm cData14214 cData4 :=
  (.ite cData14215 cData14230 cData14235)

def cData14237 : TypedTerm cData14213 cData6 :=
  (.lam cData14236)

def cData14238 : TypedTerm cData12787 cData7 :=
  (.lam cData14237)

def cData14239 : TypedFormula cData12787 :=
  (.eq cData14212 cData14238)

def cData14240 : TypedTerm cData12787 cData11 :=
  (.snd cData14211)

def cData14241 : TypedTerm cData12787 cData4 :=
  (.fst cData14240)

def cData14242 : TypedTerm cData12787 cData4 :=
  (.star cData14241)

def cData14243 : TypedTerm cData12787 cData4 :=
  (.mul cData14242 cData14241)

def cData14244 : TypedTerm cData12787 cData4 :=
  .one

def cData14245 : TypedFormula cData12787 :=
  (.eq cData14243 cData14244)

def cData14246 : TypedTerm cData12787 cData10 :=
  (.snd cData14240)

def cData14247 : TypedTerm cData12787 cData5 :=
  (.fst cData14246)

def cData14248 : TypedTerm cData12787 cData4 :=
  (.fst cData14247)

def cData14249 : TypedTerm cData12787 cData4 :=
  (.star cData14248)

def cData14250 : TypedTerm cData12787 cData4 :=
  (.mul cData14249 cData14248)

def cData14251 : TypedTerm cData12787 cData4 :=
  (.snd cData14247)

def cData14252 : TypedTerm cData12787 cData4 :=
  (.star cData14251)

def cData14253 : TypedTerm cData12787 cData4 :=
  (.mul cData14252 cData14251)

def cData14254 : TypedTerm cData12787 cData4 :=
  (.add cData14250 cData14253)

def cData14255 : TypedFormula cData12787 :=
  (.eq cData14254 cData14244)

def cData14256 : TypedFormula cData12787 :=
  (.conj cData14245 cData14255)

def cData14257 : TypedFormula cData12787 :=
  (.conj cData14239 cData14256)

def cData14258 : TypedTerm cData14213 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14259 : TypedTerm cData14213 cData11 :=
  (.snd cData14258)

def cData14260 : TypedTerm cData14213 cData10 :=
  (.snd cData14259)

def cData14261 : TypedTerm cData14213 cData5 :=
  (.fst cData14260)

def cData14262 : TypedTerm cData14213 cData4 :=
  (.fst cData14261)

def cData14263 : TypedTerm cData14213 cData4 :=
  (.star cData14262)

def cData14264 : TypedTerm cData14213 cData5 :=
  (.bound .zero)

def cData14265 : TypedTerm cData14213 cData4 :=
  (.fst cData14264)

def cData14266 : TypedTerm cData14213 cData4 :=
  (.mul cData14263 cData14265)

def cData14267 : TypedTerm cData14213 cData4 :=
  (.snd cData14261)

def cData14268 : TypedTerm cData14213 cData4 :=
  (.star cData14267)

def cData14269 : TypedTerm cData14213 cData4 :=
  (.snd cData14264)

def cData14270 : TypedTerm cData14213 cData4 :=
  (.mul cData14268 cData14269)

def cData14271 : TypedTerm cData14213 cData4 :=
  (.add cData14266 cData14270)

def cData14272 : TypedTerm cData14213 cData4 :=
  .zero

def cData14273 : TypedFormula cData14213 :=
  (.eq cData14271 cData14272)

def cData14274 : TypedTerm cData14213 cData4 :=
  (.mul cData14262 cData14269)

def cData14275 : TypedTerm cData14213 cData4 :=
  (.mul cData14267 cData14265)

def cData14276 : TypedTerm cData14213 cData4 :=
  (.neg cData14275)

def cData14277 : TypedTerm cData14213 cData4 :=
  (.add cData14274 cData14276)

def cData14278 : TypedTerm cData14213 cData4 :=
  (.fst cData14259)

def cData14279 : TypedFormula cData14213 :=
  (.eq cData14277 cData14278)

def cData14280 : TypedFormula cData14213 :=
  (.conj cData14273 cData14279)

def cData14281 : TypedTerm cData14213 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData14282 : TypedTerm cData14213 cData7 :=
  (.fst cData14281)

def cData14283 : List Ty :=
  [cData5, cData5, cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14284 : TypedTerm cData14283 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData14285 : TypedTerm cData14283 cData7 :=
  (.fst cData14284)

def cData14286 : TypedTerm cData14283 cData11 :=
  (.snd cData14284)

def cData14287 : TypedTerm cData14283 cData10 :=
  (.snd cData14286)

def cData14288 : TypedTerm cData14283 cData5 :=
  (.fst cData14287)

def cData14289 : TypedTerm cData14283 cData4 :=
  (.fst cData14288)

def cData14290 : TypedTerm cData14283 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData14291 : TypedTerm cData14283 cData4 :=
  (.fst cData14290)

def cData14292 : TypedTerm cData14283 cData4 :=
  (.star cData14291)

def cData14293 : TypedTerm cData14283 cData4 :=
  (.mul cData14289 cData14292)

def cData14294 : TypedTerm cData14283 cData4 :=
  (.star cData14289)

def cData14295 : TypedTerm cData14283 cData4 :=
  (.mul cData14291 cData14294)

def cData14296 : TypedTerm cData14283 cData4 :=
  (.neg cData14295)

def cData14297 : TypedTerm cData14283 cData4 :=
  (.add cData14293 cData14296)

def cData14298 : TypedTerm cData14283 cData4 :=
  (.snd cData14288)

def cData14299 : TypedTerm cData14283 cData4 :=
  (.snd cData14290)

def cData14300 : TypedTerm cData14283 cData4 :=
  (.star cData14299)

def cData14301 : TypedTerm cData14283 cData4 :=
  (.mul cData14298 cData14300)

def cData14302 : TypedTerm cData14283 cData4 :=
  (.star cData14298)

def cData14303 : TypedTerm cData14283 cData4 :=
  (.mul cData14299 cData14302)

def cData14304 : TypedTerm cData14283 cData4 :=
  (.neg cData14303)

def cData14305 : TypedTerm cData14283 cData4 :=
  (.add cData14301 cData14304)

def cData14306 : TypedTerm cData14283 cData4 :=
  (.add cData14297 cData14305)

def cData14307 : TypedTerm cData14283 cData4 :=
  (.add cData14297 cData14306)

def cData14308 : TypedTerm cData14283 cData5 :=
  (.bound (.succ .zero))

def cData14309 : TypedTerm cData14283 cData4 :=
  (.fst cData14308)

def cData14310 : TypedTerm cData14283 cData4 :=
  (.mul cData14307 cData14309)

def cData14311 : TypedTerm cData14283 cData4 :=
  (.mul cData14289 cData14300)

def cData14312 : TypedTerm cData14283 cData4 :=
  (.mul cData14291 cData14302)

def cData14313 : TypedTerm cData14283 cData4 :=
  (.neg cData14312)

def cData14314 : TypedTerm cData14283 cData4 :=
  (.add cData14311 cData14313)

def cData14315 : TypedTerm cData14283 cData4 :=
  (.snd cData14308)

def cData14316 : TypedTerm cData14283 cData4 :=
  (.mul cData14314 cData14315)

def cData14317 : TypedTerm cData14283 cData4 :=
  (.add cData14310 cData14316)

def cData14318 : TypedTerm cData14283 cData4 :=
  (.mul cData14298 cData14292)

def cData14319 : TypedTerm cData14283 cData4 :=
  (.mul cData14299 cData14294)

def cData14320 : TypedTerm cData14283 cData4 :=
  (.neg cData14319)

def cData14321 : TypedTerm cData14283 cData4 :=
  (.add cData14318 cData14320)

def cData14322 : TypedTerm cData14283 cData4 :=
  (.mul cData14321 cData14309)

def cData14323 : TypedTerm cData14283 cData4 :=
  (.add cData14305 cData14306)

def cData14324 : TypedTerm cData14283 cData4 :=
  (.mul cData14323 cData14315)

def cData14325 : TypedTerm cData14283 cData4 :=
  (.add cData14322 cData14324)

def cData14326 : TypedTerm cData14283 cData5 :=
  (.pair cData14317 cData14325)

def cData14327 : TypedTerm cData14283 cData6 :=
  (.app cData14285 cData14326)

def cData14328 : TypedTerm cData14283 cData5 :=
  (.bound .zero)

def cData14329 : TypedTerm cData14283 cData4 :=
  (.fst cData14328)

def cData14330 : TypedTerm cData14283 cData4 :=
  (.mul cData14307 cData14329)

def cData14331 : TypedTerm cData14283 cData4 :=
  (.snd cData14328)

def cData14332 : TypedTerm cData14283 cData4 :=
  (.mul cData14314 cData14331)

def cData14333 : TypedTerm cData14283 cData4 :=
  (.add cData14330 cData14332)

def cData14334 : TypedTerm cData14283 cData4 :=
  (.mul cData14321 cData14329)

def cData14335 : TypedTerm cData14283 cData4 :=
  (.mul cData14323 cData14331)

def cData14336 : TypedTerm cData14283 cData4 :=
  (.add cData14334 cData14335)

def cData14337 : TypedTerm cData14283 cData5 :=
  (.pair cData14333 cData14336)

def cData14338 : TypedTerm cData14283 cData4 :=
  (.app cData14327 cData14337)

def cData14339 : TypedTerm cData14214 cData6 :=
  (.lam cData14338)

def cData14340 : TypedTerm cData14213 cData7 :=
  (.lam cData14339)

def cData14341 : TypedFormula cData14213 :=
  (.eq cData14282 cData14340)

def cData14342 : TypedTerm cData14213 cData12 :=
  (.snd cData14281)

def cData14343 : TypedTerm cData14213 cData7 :=
  (.fst cData14342)

def cData14344 : TypedFormula cData14213 :=
  (.eq cData14343 cData14282)

def cData14345 : TypedTerm cData14213 cData11 :=
  (.snd cData14342)

def cData14346 : TypedTerm cData14213 cData4 :=
  (.fst cData14345)

def cData14347 : TypedFormula cData14213 :=
  (.eq cData14346 cData14278)

def cData14348 : TypedTerm cData14213 cData10 :=
  (.snd cData14345)

def cData14349 : TypedTerm cData14213 cData5 :=
  (.fst cData14348)

def cData14350 : TypedTerm cData14213 cData4 :=
  (.star cData14265)

def cData14351 : TypedTerm cData14213 cData4 :=
  (.mul cData14262 cData14350)

def cData14352 : TypedTerm cData14213 cData4 :=
  (.mul cData14265 cData14263)

def cData14353 : TypedTerm cData14213 cData4 :=
  (.neg cData14352)

def cData14354 : TypedTerm cData14213 cData4 :=
  (.add cData14351 cData14353)

def cData14355 : TypedTerm cData14213 cData4 :=
  (.star cData14269)

def cData14356 : TypedTerm cData14213 cData4 :=
  (.mul cData14267 cData14355)

def cData14357 : TypedTerm cData14213 cData4 :=
  (.mul cData14269 cData14268)

def cData14358 : TypedTerm cData14213 cData4 :=
  (.neg cData14357)

def cData14359 : TypedTerm cData14213 cData4 :=
  (.add cData14356 cData14358)

def cData14360 : TypedTerm cData14213 cData4 :=
  (.add cData14354 cData14359)

def cData14361 : TypedTerm cData14213 cData4 :=
  (.add cData14354 cData14360)

def cData14362 : TypedTerm cData14213 cData4 :=
  (.mul cData14361 cData14262)

def cData14363 : TypedTerm cData14213 cData4 :=
  (.mul cData14262 cData14355)

def cData14364 : TypedTerm cData14213 cData4 :=
  (.mul cData14265 cData14268)

def cData14365 : TypedTerm cData14213 cData4 :=
  (.neg cData14364)

def cData14366 : TypedTerm cData14213 cData4 :=
  (.add cData14363 cData14365)

def cData14367 : TypedTerm cData14213 cData4 :=
  (.mul cData14366 cData14267)

def cData14368 : TypedTerm cData14213 cData4 :=
  (.add cData14362 cData14367)

def cData14369 : TypedTerm cData14213 cData4 :=
  (.mul cData14267 cData14350)

def cData14370 : TypedTerm cData14213 cData4 :=
  (.mul cData14269 cData14263)

def cData14371 : TypedTerm cData14213 cData4 :=
  (.neg cData14370)

def cData14372 : TypedTerm cData14213 cData4 :=
  (.add cData14369 cData14371)

def cData14373 : TypedTerm cData14213 cData4 :=
  (.mul cData14372 cData14262)

def cData14374 : TypedTerm cData14213 cData4 :=
  (.add cData14359 cData14360)

def cData14375 : TypedTerm cData14213 cData4 :=
  (.mul cData14374 cData14267)

def cData14376 : TypedTerm cData14213 cData4 :=
  (.add cData14373 cData14375)

def cData14377 : TypedTerm cData14213 cData5 :=
  (.pair cData14368 cData14376)

def cData14378 : TypedFormula cData14213 :=
  (.eq cData14349 cData14377)

def cData14379 : List Ty :=
  [cData8, cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14380 : List Ty :=
  [cData16, cData8, cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14381 : TypedTerm cData14380 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData14382 : TypedTerm cData14380 cData11 :=
  (.snd cData14381)

def cData14383 : TypedTerm cData14380 cData10 :=
  (.snd cData14382)

def cData14384 : TypedTerm cData14380 cData9 :=
  (.snd cData14383)

def cData14385 : TypedTerm cData14380 cData8 :=
  (.bound (.succ .zero))

def cData14386 : TypedTerm cData14380 cData6 :=
  (.app cData14384 cData14385)

def cData14387 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14388 : TypedTerm cData14387 cData16 :=
  (.bound (.succ .zero))

def cData14389 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14390 : TypedTerm cData14389 cData15 :=
  (.bound .zero)

def cData14391 : TypedTerm cData14389 cData4 :=
  (.fst cData14390)

def cData14392 : TypedTerm cData14389 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData14393 : TypedTerm cData14389 cData4 :=
  .one

def cData14394 : TypedTerm cData14389 cData5 :=
  (.bound (.succ .zero))

def cData14395 : TypedTerm cData14389 cData4 :=
  (.fst cData14394)

def cData14396 : TypedTerm cData14389 cData5 :=
  (.snd cData14390)

def cData14397 : TypedTerm cData14389 cData4 :=
  (.fst cData14396)

def cData14398 : TypedTerm cData14389 cData4 :=
  (.star cData14397)

def cData14399 : TypedTerm cData14389 cData4 :=
  (.mul cData14395 cData14398)

def cData14400 : TypedTerm cData14389 cData4 :=
  (.snd cData14394)

def cData14401 : TypedTerm cData14389 cData4 :=
  (.snd cData14396)

def cData14402 : TypedTerm cData14389 cData4 :=
  (.star cData14401)

def cData14403 : TypedTerm cData14389 cData4 :=
  (.mul cData14400 cData14402)

def cData14404 : TypedTerm cData14389 cData4 :=
  (.add cData14399 cData14403)

def cData14405 : TypedTerm cData14389 cData4 :=
  (.add cData14393 cData14404)

def cData14406 : TypedTerm cData14389 cData4 :=
  (.mul cData14405 cData14405)

def cData14407 : TypedTerm cData14389 cData4 :=
  (.mul cData14406 cData14405)

def cData14408 : TypedTerm cData14389 cData4 :=
  (.neg cData14404)

def cData14409 : TypedTerm cData14389 cData4 :=
  (.add cData14393 cData14408)

def cData14410 : TypedTerm cData14389 cData4 :=
  (.mul cData14409 cData14409)

def cData14411 : TypedTerm cData14389 cData4 :=
  (.mul cData14410 cData14409)

def cData14412 : TypedTerm cData14389 cData4 :=
  (.inv cData14411)

def cData14413 : TypedTerm cData14389 cData4 :=
  (.ite cData14392 cData14407 cData14412)

def cData14414 : TypedTerm cData14389 cData4 :=
  (.mul cData14391 cData14413)

def cData14415 : TypedTerm cData14387 cData4 :=
  (.sum cData14388 cData14414)

def cData14416 : TypedTerm cData14380 cData6 :=
  (.lam cData14415)

def cData14417 : TypedFormula cData14380 :=
  (.eq cData14386 cData14416)

def cData14418 : TypedTerm cData14380 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14419 : TypedTerm cData14380 cData12 :=
  (.snd cData14418)

def cData14420 : TypedTerm cData14380 cData11 :=
  (.snd cData14419)

def cData14421 : TypedTerm cData14380 cData10 :=
  (.snd cData14420)

def cData14422 : TypedTerm cData14380 cData9 :=
  (.snd cData14421)

def cData14423 : TypedTerm cData14380 cData6 :=
  (.app cData14422 cData14385)

def cData14424 : TypedTerm cData14389 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData14425 : TypedTerm cData14389 cData11 :=
  (.snd cData14424)

def cData14426 : TypedTerm cData14389 cData10 :=
  (.snd cData14425)

def cData14427 : TypedTerm cData14389 cData5 :=
  (.fst cData14426)

def cData14428 : TypedTerm cData14389 cData4 :=
  (.fst cData14427)

def cData14429 : TypedTerm cData14389 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData14430 : TypedTerm cData14389 cData4 :=
  (.fst cData14429)

def cData14431 : TypedTerm cData14389 cData4 :=
  (.star cData14430)

def cData14432 : TypedTerm cData14389 cData4 :=
  (.mul cData14428 cData14431)

def cData14433 : TypedTerm cData14389 cData4 :=
  (.star cData14428)

def cData14434 : TypedTerm cData14389 cData4 :=
  (.mul cData14430 cData14433)

def cData14435 : TypedTerm cData14389 cData4 :=
  (.neg cData14434)

def cData14436 : TypedTerm cData14389 cData4 :=
  (.add cData14432 cData14435)

def cData14437 : TypedTerm cData14389 cData4 :=
  (.snd cData14427)

def cData14438 : TypedTerm cData14389 cData4 :=
  (.snd cData14429)

def cData14439 : TypedTerm cData14389 cData4 :=
  (.star cData14438)

def cData14440 : TypedTerm cData14389 cData4 :=
  (.mul cData14437 cData14439)

def cData14441 : TypedTerm cData14389 cData4 :=
  (.star cData14437)

def cData14442 : TypedTerm cData14389 cData4 :=
  (.mul cData14438 cData14441)

def cData14443 : TypedTerm cData14389 cData4 :=
  (.neg cData14442)

def cData14444 : TypedTerm cData14389 cData4 :=
  (.add cData14440 cData14443)

def cData14445 : TypedTerm cData14389 cData4 :=
  (.add cData14436 cData14444)

def cData14446 : TypedTerm cData14389 cData4 :=
  (.add cData14436 cData14445)

def cData14447 : TypedTerm cData14389 cData4 :=
  (.mul cData14446 cData14397)

def cData14448 : TypedTerm cData14389 cData4 :=
  (.mul cData14428 cData14439)

def cData14449 : TypedTerm cData14389 cData4 :=
  (.mul cData14430 cData14441)

def cData14450 : TypedTerm cData14389 cData4 :=
  (.neg cData14449)

def cData14451 : TypedTerm cData14389 cData4 :=
  (.add cData14448 cData14450)

def cData14452 : TypedTerm cData14389 cData4 :=
  (.mul cData14451 cData14401)

def cData14453 : TypedTerm cData14389 cData4 :=
  (.add cData14447 cData14452)

def cData14454 : TypedTerm cData14389 cData4 :=
  (.mul cData14437 cData14431)

def cData14455 : TypedTerm cData14389 cData4 :=
  (.mul cData14438 cData14433)

def cData14456 : TypedTerm cData14389 cData4 :=
  (.neg cData14455)

def cData14457 : TypedTerm cData14389 cData4 :=
  (.add cData14454 cData14456)

def cData14458 : TypedTerm cData14389 cData4 :=
  (.mul cData14457 cData14397)

def cData14459 : TypedTerm cData14389 cData4 :=
  (.add cData14444 cData14445)

def cData14460 : TypedTerm cData14389 cData4 :=
  (.mul cData14459 cData14401)

def cData14461 : TypedTerm cData14389 cData4 :=
  (.add cData14458 cData14460)

def cData14462 : TypedTerm cData14389 cData5 :=
  (.pair cData14453 cData14461)

def cData14463 : TypedTerm cData14389 cData4 :=
  (.fst cData14462)

def cData14464 : TypedTerm cData14389 cData4 :=
  (.star cData14463)

def cData14465 : TypedTerm cData14389 cData4 :=
  (.mul cData14395 cData14464)

def cData14466 : TypedTerm cData14389 cData4 :=
  (.snd cData14462)

def cData14467 : TypedTerm cData14389 cData4 :=
  (.star cData14466)

def cData14468 : TypedTerm cData14389 cData4 :=
  (.mul cData14400 cData14467)

def cData14469 : TypedTerm cData14389 cData4 :=
  (.add cData14465 cData14468)

def cData14470 : TypedTerm cData14389 cData4 :=
  (.add cData14393 cData14469)

def cData14471 : TypedTerm cData14389 cData4 :=
  (.mul cData14470 cData14470)

def cData14472 : TypedTerm cData14389 cData4 :=
  (.mul cData14471 cData14470)

def cData14473 : TypedTerm cData14389 cData4 :=
  (.neg cData14469)

def cData14474 : TypedTerm cData14389 cData4 :=
  (.add cData14393 cData14473)

def cData14475 : TypedTerm cData14389 cData4 :=
  (.mul cData14474 cData14474)

def cData14476 : TypedTerm cData14389 cData4 :=
  (.mul cData14475 cData14474)

def cData14477 : TypedTerm cData14389 cData4 :=
  (.inv cData14476)

def cData14478 : TypedTerm cData14389 cData4 :=
  (.ite cData14392 cData14472 cData14477)

def cData14479 : TypedTerm cData14389 cData4 :=
  (.mul cData14391 cData14478)

def cData14480 : TypedTerm cData14387 cData4 :=
  (.sum cData14388 cData14479)

def cData14481 : TypedTerm cData14380 cData6 :=
  (.lam cData14480)

def cData14482 : TypedFormula cData14380 :=
  (.eq cData14423 cData14481)

def cData14483 : TypedFormula cData14380 :=
  (.imp cData14417 cData14482)

def cData14484 : TypedFormula cData14379 :=
  (.all cData16 cData14483)

def cData14485 : TypedFormula cData14213 :=
  (.all cData8 cData14484)

def cData14486 : TypedFormula cData14213 :=
  (.conj cData14378 cData14485)

def cData14487 : TypedFormula cData14213 :=
  (.conj cData14347 cData14486)

def cData14488 : TypedFormula cData14213 :=
  (.conj cData14344 cData14487)

def cData14489 : TypedFormula cData14213 :=
  (.conj cData14341 cData14488)

def cData14490 : TypedFormula cData14213 :=
  (.conj cData14280 cData14489)

def cData14491 : TypedFormula cData12787 :=
  (.ex cData5 cData14490)

def cData14492 : TypedFormula cData12787 :=
  (.conj cData14257 cData14491)

def cData14493 : TypedFormula cData12787 :=
  (.conj cData14210 cData14492)

def cData14494 : TypedTerm cData12787 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData14495 : TypedTerm cData12787 cData4 :=
  (.fst cData14494)

def cData14496 : TypedTerm cData12787 cData4 :=
  (.mul cData14249 cData14495)

def cData14497 : TypedTerm cData12787 cData4 :=
  (.snd cData14494)

def cData14498 : TypedTerm cData12787 cData4 :=
  (.mul cData14252 cData14497)

def cData14499 : TypedTerm cData12787 cData4 :=
  (.add cData14496 cData14498)

def cData14500 : TypedTerm cData12787 cData4 :=
  .zero

def cData14501 : TypedFormula cData12787 :=
  (.eq cData14499 cData14500)

def cData14502 : TypedTerm cData12787 cData4 :=
  (.mul cData14248 cData14497)

def cData14503 : TypedTerm cData12787 cData4 :=
  (.mul cData14251 cData14495)

def cData14504 : TypedTerm cData12787 cData4 :=
  (.neg cData14503)

def cData14505 : TypedTerm cData12787 cData4 :=
  (.add cData14502 cData14504)

def cData14506 : TypedFormula cData12787 :=
  (.eq cData14505 cData14241)

def cData14507 : TypedFormula cData12787 :=
  (.conj cData14501 cData14506)

def cData14508 : TypedTerm cData14213 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData14509 : TypedFormula cData14213 :=
  (.eq cData14264 cData14508)

def cData14510 : TypedFormula cData14213 :=
  (.imp cData14280 cData14509)

def cData14511 : TypedFormula cData12787 :=
  (.all cData5 cData14510)

def cData14512 : TypedFormula cData12787 :=
  (.conj cData14507 cData14511)

def cData14513 : TypedTerm cData14170 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData14514 : TypedTerm cData14170 cData11 :=
  (.snd cData14513)

def cData14515 : TypedTerm cData14170 cData10 :=
  (.snd cData14514)

def cData14516 : TypedTerm cData14170 cData9 :=
  (.snd cData14515)

def cData14517 : TypedTerm cData14170 cData6 :=
  (.app cData14516 cData14176)

def cData14518 : TypedFormula cData14170 :=
  (.eq cData14517 cData14207)

def cData14519 : TypedFormula cData14169 :=
  (.ex cData16 cData14518)

def cData14520 : TypedFormula cData12787 :=
  (.all cData8 cData14519)

def cData14521 : TypedFormula cData12787 :=
  (.conj cData14520 cData14257)

def cData14522 : List (TypedFormula cData12787) :=
  [cData14493, cData14512, cData14521]

def cData14523 : TypedTerm cData12790 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14524 : TypedTerm cData12790 cData12 :=
  (.snd cData14523)

def cData14525 : TypedTerm cData12790 cData11 :=
  (.snd cData14524)

def cData14526 : TypedTerm cData12790 cData10 :=
  (.snd cData14525)

def cData14527 : TypedTerm cData12790 cData9 :=
  (.snd cData14526)

def cData14528 : TypedTerm cData12790 cData6 :=
  (.app cData14527 cData12795)

def cData14529 : TypedTerm cData12799 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData14530 : TypedTerm cData12799 cData4 :=
  (.ite cData14529 cData12817 cData12822)

def cData14531 : TypedTerm cData12799 cData4 :=
  (.mul cData12801 cData14530)

def cData14532 : TypedTerm cData12797 cData4 :=
  (.sum cData12798 cData14531)

def cData14533 : TypedTerm cData12790 cData6 :=
  (.lam cData14532)

def cData14534 : TypedFormula cData12790 :=
  (.eq cData14528 cData14533)

def cData14535 : TypedFormula cData12789 :=
  (.ex cData16 cData14534)

def cData14536 : TypedFormula cData12788 :=
  (.all cData8 cData14535)

def cData14537 : TypedTerm cData12788 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14538 : TypedTerm cData12788 cData7 :=
  (.fst cData14537)

def cData14539 : TypedTerm cData12869 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData14540 : TypedTerm cData12869 cData4 :=
  (.ite cData14539 cData12885 cData12890)

def cData14541 : TypedTerm cData12830 cData6 :=
  (.lam cData14540)

def cData14542 : TypedTerm cData12788 cData7 :=
  (.lam cData14541)

def cData14543 : TypedFormula cData12788 :=
  (.eq cData14538 cData14542)

def cData14544 : TypedTerm cData12788 cData11 :=
  (.snd cData14537)

def cData14545 : TypedTerm cData12788 cData4 :=
  (.fst cData14544)

def cData14546 : TypedTerm cData12788 cData4 :=
  (.star cData14545)

def cData14547 : TypedTerm cData12788 cData4 :=
  (.mul cData14546 cData14545)

def cData14548 : TypedFormula cData12788 :=
  (.eq cData14547 cData12899)

def cData14549 : TypedTerm cData12788 cData10 :=
  (.snd cData14544)

def cData14550 : TypedTerm cData12788 cData5 :=
  (.fst cData14549)

def cData14551 : TypedTerm cData12788 cData4 :=
  (.fst cData14550)

def cData14552 : TypedTerm cData12788 cData4 :=
  (.star cData14551)

def cData14553 : TypedTerm cData12788 cData4 :=
  (.mul cData14552 cData14551)

def cData14554 : TypedTerm cData12788 cData4 :=
  (.snd cData14550)

def cData14555 : TypedTerm cData12788 cData4 :=
  (.star cData14554)

def cData14556 : TypedTerm cData12788 cData4 :=
  (.mul cData14555 cData14554)

def cData14557 : TypedTerm cData12788 cData4 :=
  (.add cData14553 cData14556)

def cData14558 : TypedFormula cData12788 :=
  (.eq cData14557 cData12899)

def cData14559 : TypedFormula cData12788 :=
  (.conj cData14548 cData14558)

def cData14560 : TypedFormula cData12788 :=
  (.conj cData14543 cData14559)

def cData14561 : TypedTerm cData12830 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData14562 : TypedTerm cData12830 cData11 :=
  (.snd cData14561)

def cData14563 : TypedTerm cData12830 cData10 :=
  (.snd cData14562)

def cData14564 : TypedTerm cData12830 cData5 :=
  (.fst cData14563)

def cData14565 : TypedTerm cData12830 cData4 :=
  (.fst cData14564)

def cData14566 : TypedTerm cData12830 cData4 :=
  (.star cData14565)

def cData14567 : TypedTerm cData12830 cData4 :=
  (.mul cData14566 cData12838)

def cData14568 : TypedTerm cData12830 cData4 :=
  (.snd cData14564)

def cData14569 : TypedTerm cData12830 cData4 :=
  (.star cData14568)

def cData14570 : TypedTerm cData12830 cData4 :=
  (.mul cData14569 cData12842)

def cData14571 : TypedTerm cData12830 cData4 :=
  (.add cData14567 cData14570)

def cData14572 : TypedFormula cData12830 :=
  (.eq cData14571 cData12845)

def cData14573 : TypedTerm cData12830 cData4 :=
  (.mul cData14565 cData12842)

def cData14574 : TypedTerm cData12830 cData4 :=
  (.mul cData14568 cData12838)

def cData14575 : TypedTerm cData12830 cData4 :=
  (.neg cData14574)

def cData14576 : TypedTerm cData12830 cData4 :=
  (.add cData14573 cData14575)

def cData14577 : TypedTerm cData12830 cData4 :=
  (.fst cData14562)

def cData14578 : TypedFormula cData12830 :=
  (.eq cData14576 cData14577)

def cData14579 : TypedFormula cData12830 :=
  (.conj cData14572 cData14578)

def cData14580 : TypedTerm cData12830 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData14581 : TypedTerm cData12830 cData7 :=
  (.fst cData14580)

def cData14582 : TypedTerm cData12915 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData14583 : TypedTerm cData12915 cData7 :=
  (.fst cData14582)

def cData14584 : TypedTerm cData12915 cData11 :=
  (.snd cData14582)

def cData14585 : TypedTerm cData12915 cData10 :=
  (.snd cData14584)

def cData14586 : TypedTerm cData12915 cData5 :=
  (.fst cData14585)

def cData14587 : TypedTerm cData12915 cData4 :=
  (.fst cData14586)

def cData14588 : TypedTerm cData12915 cData4 :=
  (.mul cData14587 cData12924)

def cData14589 : TypedTerm cData12915 cData4 :=
  (.star cData14587)

def cData14590 : TypedTerm cData12915 cData4 :=
  (.mul cData12923 cData14589)

def cData14591 : TypedTerm cData12915 cData4 :=
  (.neg cData14590)

def cData14592 : TypedTerm cData12915 cData4 :=
  (.add cData14588 cData14591)

def cData14593 : TypedTerm cData12915 cData4 :=
  (.snd cData14586)

def cData14594 : TypedTerm cData12915 cData4 :=
  (.mul cData14593 cData12932)

def cData14595 : TypedTerm cData12915 cData4 :=
  (.star cData14593)

def cData14596 : TypedTerm cData12915 cData4 :=
  (.mul cData12931 cData14595)

def cData14597 : TypedTerm cData12915 cData4 :=
  (.neg cData14596)

def cData14598 : TypedTerm cData12915 cData4 :=
  (.add cData14594 cData14597)

def cData14599 : TypedTerm cData12915 cData4 :=
  (.add cData14592 cData14598)

def cData14600 : TypedTerm cData12915 cData4 :=
  (.add cData14592 cData14599)

def cData14601 : TypedTerm cData12915 cData4 :=
  (.mul cData14600 cData12941)

def cData14602 : TypedTerm cData12915 cData4 :=
  (.mul cData14587 cData12932)

def cData14603 : TypedTerm cData12915 cData4 :=
  (.mul cData12923 cData14595)

def cData14604 : TypedTerm cData12915 cData4 :=
  (.neg cData14603)

def cData14605 : TypedTerm cData12915 cData4 :=
  (.add cData14602 cData14604)

def cData14606 : TypedTerm cData12915 cData4 :=
  (.mul cData14605 cData12947)

def cData14607 : TypedTerm cData12915 cData4 :=
  (.add cData14601 cData14606)

def cData14608 : TypedTerm cData12915 cData4 :=
  (.mul cData14593 cData12924)

def cData14609 : TypedTerm cData12915 cData4 :=
  (.mul cData12931 cData14589)

def cData14610 : TypedTerm cData12915 cData4 :=
  (.neg cData14609)

def cData14611 : TypedTerm cData12915 cData4 :=
  (.add cData14608 cData14610)

def cData14612 : TypedTerm cData12915 cData4 :=
  (.mul cData14611 cData12941)

def cData14613 : TypedTerm cData12915 cData4 :=
  (.add cData14598 cData14599)

def cData14614 : TypedTerm cData12915 cData4 :=
  (.mul cData14613 cData12947)

def cData14615 : TypedTerm cData12915 cData4 :=
  (.add cData14612 cData14614)

def cData14616 : TypedTerm cData12915 cData5 :=
  (.pair cData14607 cData14615)

def cData14617 : TypedTerm cData12915 cData6 :=
  (.app cData14583 cData14616)

def cData14618 : TypedTerm cData12915 cData4 :=
  (.mul cData14600 cData12961)

def cData14619 : TypedTerm cData12915 cData4 :=
  (.mul cData14605 cData12963)

def cData14620 : TypedTerm cData12915 cData4 :=
  (.add cData14618 cData14619)

def cData14621 : TypedTerm cData12915 cData4 :=
  (.mul cData14611 cData12961)

def cData14622 : TypedTerm cData12915 cData4 :=
  (.mul cData14613 cData12963)

def cData14623 : TypedTerm cData12915 cData4 :=
  (.add cData14621 cData14622)

def cData14624 : TypedTerm cData12915 cData5 :=
  (.pair cData14620 cData14623)

def cData14625 : TypedTerm cData12915 cData4 :=
  (.app cData14617 cData14624)

def cData14626 : TypedTerm cData12869 cData6 :=
  (.lam cData14625)

def cData14627 : TypedTerm cData12830 cData7 :=
  (.lam cData14626)

def cData14628 : TypedFormula cData12830 :=
  (.eq cData14581 cData14627)

def cData14629 : TypedTerm cData12830 cData12 :=
  (.snd cData14580)

def cData14630 : TypedTerm cData12830 cData7 :=
  (.fst cData14629)

def cData14631 : TypedFormula cData12830 :=
  (.eq cData14630 cData14581)

def cData14632 : TypedTerm cData12830 cData11 :=
  (.snd cData14629)

def cData14633 : TypedTerm cData12830 cData4 :=
  (.fst cData14632)

def cData14634 : TypedFormula cData12830 :=
  (.eq cData14633 cData14577)

def cData14635 : TypedTerm cData12830 cData10 :=
  (.snd cData14632)

def cData14636 : TypedTerm cData12830 cData5 :=
  (.fst cData14635)

def cData14637 : TypedTerm cData12830 cData4 :=
  (.mul cData14565 cData12982)

def cData14638 : TypedTerm cData12830 cData4 :=
  (.mul cData12838 cData14566)

def cData14639 : TypedTerm cData12830 cData4 :=
  (.neg cData14638)

def cData14640 : TypedTerm cData12830 cData4 :=
  (.add cData14637 cData14639)

def cData14641 : TypedTerm cData12830 cData4 :=
  (.mul cData14568 cData12987)

def cData14642 : TypedTerm cData12830 cData4 :=
  (.mul cData12842 cData14569)

def cData14643 : TypedTerm cData12830 cData4 :=
  (.neg cData14642)

def cData14644 : TypedTerm cData12830 cData4 :=
  (.add cData14641 cData14643)

def cData14645 : TypedTerm cData12830 cData4 :=
  (.add cData14640 cData14644)

def cData14646 : TypedTerm cData12830 cData4 :=
  (.add cData14640 cData14645)

def cData14647 : TypedTerm cData12830 cData4 :=
  (.mul cData14646 cData14565)

def cData14648 : TypedTerm cData12830 cData4 :=
  (.mul cData14565 cData12987)

def cData14649 : TypedTerm cData12830 cData4 :=
  (.mul cData12838 cData14569)

def cData14650 : TypedTerm cData12830 cData4 :=
  (.neg cData14649)

def cData14651 : TypedTerm cData12830 cData4 :=
  (.add cData14648 cData14650)

def cData14652 : TypedTerm cData12830 cData4 :=
  (.mul cData14651 cData14568)

def cData14653 : TypedTerm cData12830 cData4 :=
  (.add cData14647 cData14652)

def cData14654 : TypedTerm cData12830 cData4 :=
  (.mul cData14568 cData12982)

def cData14655 : TypedTerm cData12830 cData4 :=
  (.mul cData12842 cData14566)

def cData14656 : TypedTerm cData12830 cData4 :=
  (.neg cData14655)

def cData14657 : TypedTerm cData12830 cData4 :=
  (.add cData14654 cData14656)

def cData14658 : TypedTerm cData12830 cData4 :=
  (.mul cData14657 cData14565)

def cData14659 : TypedTerm cData12830 cData4 :=
  (.add cData14644 cData14645)

def cData14660 : TypedTerm cData12830 cData4 :=
  (.mul cData14659 cData14568)

def cData14661 : TypedTerm cData12830 cData4 :=
  (.add cData14658 cData14660)

def cData14662 : TypedTerm cData12830 cData5 :=
  (.pair cData14653 cData14661)

def cData14663 : TypedFormula cData12830 :=
  (.eq cData14636 cData14662)

def cData14664 : TypedTerm cData13012 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData14665 : TypedTerm cData13012 cData11 :=
  (.snd cData14664)

def cData14666 : TypedTerm cData13012 cData10 :=
  (.snd cData14665)

def cData14667 : TypedTerm cData13012 cData9 :=
  (.snd cData14666)

def cData14668 : TypedTerm cData13012 cData6 :=
  (.app cData14667 cData13017)

def cData14669 : TypedTerm cData13021 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData14670 : TypedTerm cData13021 cData4 :=
  (.ite cData14669 cData13039 cData13044)

def cData14671 : TypedTerm cData13021 cData4 :=
  (.mul cData13023 cData14670)

def cData14672 : TypedTerm cData13019 cData4 :=
  (.sum cData13020 cData14671)

def cData14673 : TypedTerm cData13012 cData6 :=
  (.lam cData14672)

def cData14674 : TypedFormula cData13012 :=
  (.eq cData14668 cData14673)

def cData14675 : TypedTerm cData13012 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData14676 : TypedTerm cData13012 cData12 :=
  (.snd cData14675)

def cData14677 : TypedTerm cData13012 cData11 :=
  (.snd cData14676)

def cData14678 : TypedTerm cData13012 cData10 :=
  (.snd cData14677)

def cData14679 : TypedTerm cData13012 cData9 :=
  (.snd cData14678)

def cData14680 : TypedTerm cData13012 cData6 :=
  (.app cData14679 cData13017)

def cData14681 : TypedTerm cData13021 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData14682 : TypedTerm cData13021 cData11 :=
  (.snd cData14681)

def cData14683 : TypedTerm cData13021 cData10 :=
  (.snd cData14682)

def cData14684 : TypedTerm cData13021 cData5 :=
  (.fst cData14683)

def cData14685 : TypedTerm cData13021 cData4 :=
  (.fst cData14684)

def cData14686 : TypedTerm cData13021 cData4 :=
  (.mul cData14685 cData13063)

def cData14687 : TypedTerm cData13021 cData4 :=
  (.star cData14685)

def cData14688 : TypedTerm cData13021 cData4 :=
  (.mul cData13062 cData14687)

def cData14689 : TypedTerm cData13021 cData4 :=
  (.neg cData14688)

def cData14690 : TypedTerm cData13021 cData4 :=
  (.add cData14686 cData14689)

def cData14691 : TypedTerm cData13021 cData4 :=
  (.snd cData14684)

def cData14692 : TypedTerm cData13021 cData4 :=
  (.mul cData14691 cData13071)

def cData14693 : TypedTerm cData13021 cData4 :=
  (.star cData14691)

def cData14694 : TypedTerm cData13021 cData4 :=
  (.mul cData13070 cData14693)

def cData14695 : TypedTerm cData13021 cData4 :=
  (.neg cData14694)

def cData14696 : TypedTerm cData13021 cData4 :=
  (.add cData14692 cData14695)

def cData14697 : TypedTerm cData13021 cData4 :=
  (.add cData14690 cData14696)

def cData14698 : TypedTerm cData13021 cData4 :=
  (.add cData14690 cData14697)

def cData14699 : TypedTerm cData13021 cData4 :=
  (.mul cData14698 cData13029)

def cData14700 : TypedTerm cData13021 cData4 :=
  (.mul cData14685 cData13071)

def cData14701 : TypedTerm cData13021 cData4 :=
  (.mul cData13062 cData14693)

def cData14702 : TypedTerm cData13021 cData4 :=
  (.neg cData14701)

def cData14703 : TypedTerm cData13021 cData4 :=
  (.add cData14700 cData14702)

def cData14704 : TypedTerm cData13021 cData4 :=
  (.mul cData14703 cData13033)

def cData14705 : TypedTerm cData13021 cData4 :=
  (.add cData14699 cData14704)

def cData14706 : TypedTerm cData13021 cData4 :=
  (.mul cData14691 cData13063)

def cData14707 : TypedTerm cData13021 cData4 :=
  (.mul cData13070 cData14687)

def cData14708 : TypedTerm cData13021 cData4 :=
  (.neg cData14707)

def cData14709 : TypedTerm cData13021 cData4 :=
  (.add cData14706 cData14708)

def cData14710 : TypedTerm cData13021 cData4 :=
  (.mul cData14709 cData13029)

def cData14711 : TypedTerm cData13021 cData4 :=
  (.add cData14696 cData14697)

def cData14712 : TypedTerm cData13021 cData4 :=
  (.mul cData14711 cData13033)

def cData14713 : TypedTerm cData13021 cData4 :=
  (.add cData14710 cData14712)

def cData14714 : TypedTerm cData13021 cData5 :=
  (.pair cData14705 cData14713)

def cData14715 : TypedTerm cData13021 cData4 :=
  (.fst cData14714)

def cData14716 : TypedTerm cData13021 cData4 :=
  (.star cData14715)

def cData14717 : TypedTerm cData13021 cData4 :=
  (.mul cData13027 cData14716)

def cData14718 : TypedTerm cData13021 cData4 :=
  (.snd cData14714)

def cData14719 : TypedTerm cData13021 cData4 :=
  (.star cData14718)

def cData14720 : TypedTerm cData13021 cData4 :=
  (.mul cData13032 cData14719)

def cData14721 : TypedTerm cData13021 cData4 :=
  (.add cData14717 cData14720)

def cData14722 : TypedTerm cData13021 cData4 :=
  (.add cData13025 cData14721)

def cData14723 : TypedTerm cData13021 cData4 :=
  (.mul cData14722 cData14722)

def cData14724 : TypedTerm cData13021 cData4 :=
  (.mul cData14723 cData14722)

def cData14725 : TypedTerm cData13021 cData4 :=
  (.neg cData14721)

def cData14726 : TypedTerm cData13021 cData4 :=
  (.add cData13025 cData14725)

def cData14727 : TypedTerm cData13021 cData4 :=
  (.mul cData14726 cData14726)

def cData14728 : TypedTerm cData13021 cData4 :=
  (.mul cData14727 cData14726)

def cData14729 : TypedTerm cData13021 cData4 :=
  (.inv cData14728)

def cData14730 : TypedTerm cData13021 cData4 :=
  (.ite cData14669 cData14724 cData14729)

def cData14731 : TypedTerm cData13021 cData4 :=
  (.mul cData13023 cData14730)

def cData14732 : TypedTerm cData13019 cData4 :=
  (.sum cData13020 cData14731)

def cData14733 : TypedTerm cData13012 cData6 :=
  (.lam cData14732)

def cData14734 : TypedFormula cData13012 :=
  (.eq cData14680 cData14733)

def cData14735 : TypedFormula cData13012 :=
  (.imp cData14674 cData14734)

def cData14736 : TypedFormula cData13011 :=
  (.all cData16 cData14735)

def cData14737 : TypedFormula cData12830 :=
  (.all cData8 cData14736)

def cData14738 : TypedFormula cData12830 :=
  (.conj cData14663 cData14737)

def cData14739 : TypedFormula cData12830 :=
  (.conj cData14634 cData14738)

def cData14740 : TypedFormula cData12830 :=
  (.conj cData14631 cData14739)

def cData14741 : TypedFormula cData12830 :=
  (.conj cData14628 cData14740)

def cData14742 : TypedFormula cData12830 :=
  (.conj cData14579 cData14741)

def cData14743 : TypedFormula cData12788 :=
  (.ex cData5 cData14742)

def cData14744 : TypedFormula cData12788 :=
  (.conj cData14560 cData14743)

def cData14745 : TypedFormula cData12788 :=
  (.conj cData14536 cData14744)

def cData14746 : TypedTerm cData12788 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData14747 : TypedTerm cData12788 cData4 :=
  (.fst cData14746)

def cData14748 : TypedTerm cData12788 cData4 :=
  (.mul cData14552 cData14747)

def cData14749 : TypedTerm cData12788 cData4 :=
  (.snd cData14746)

def cData14750 : TypedTerm cData12788 cData4 :=
  (.mul cData14555 cData14749)

def cData14751 : TypedTerm cData12788 cData4 :=
  (.add cData14748 cData14750)

def cData14752 : TypedTerm cData12788 cData4 :=
  .zero

def cData14753 : TypedFormula cData12788 :=
  (.eq cData14751 cData14752)

def cData14754 : TypedTerm cData12788 cData4 :=
  (.mul cData14551 cData14749)

def cData14755 : TypedTerm cData12788 cData4 :=
  (.mul cData14554 cData14747)

def cData14756 : TypedTerm cData12788 cData4 :=
  (.neg cData14755)

def cData14757 : TypedTerm cData12788 cData4 :=
  (.add cData14754 cData14756)

def cData14758 : TypedFormula cData12788 :=
  (.eq cData14757 cData14545)

def cData14759 : TypedFormula cData12788 :=
  (.conj cData14753 cData14758)

def cData14760 : TypedTerm cData12830 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14761 : TypedFormula cData12830 :=
  (.eq cData12837 cData14760)

def cData14762 : TypedFormula cData12830 :=
  (.imp cData14579 cData14761)

def cData14763 : TypedFormula cData12788 :=
  (.all cData5 cData14762)

def cData14764 : TypedFormula cData12788 :=
  (.conj cData14759 cData14763)

def cData14765 : TypedTerm cData12790 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData14766 : TypedTerm cData12790 cData11 :=
  (.snd cData14765)

def cData14767 : TypedTerm cData12790 cData10 :=
  (.snd cData14766)

def cData14768 : TypedTerm cData12790 cData9 :=
  (.snd cData14767)

def cData14769 : TypedTerm cData12790 cData6 :=
  (.app cData14768 cData12795)

def cData14770 : TypedFormula cData12790 :=
  (.eq cData14769 cData14533)

def cData14771 : TypedFormula cData12789 :=
  (.ex cData16 cData14770)

def cData14772 : TypedFormula cData12788 :=
  (.all cData8 cData14771)

def cData14773 : TypedFormula cData12788 :=
  (.conj cData14772 cData14560)

def cData14774 : List (TypedFormula cData12788) :=
  [cData14745, cData14764, cData14773]

def cData14775 : List (TypedFormula cData12788) :=
  [cData12829, cData14745, cData14764, cData14773]

def cData14776 : List (TypedFormula cData12788) :=
  [cData12857, cData12829, cData14745, cData14764, cData14773]

def cData14777 : List (TypedFormula cData12788) :=
  [cData13125, cData12857, cData12829, cData14745, cData14764, cData14773]

def cData14778 : List (TypedFormula cData12788) :=
  [cData13164, cData13125, cData12857, cData12829, cData14745, cData14764, cData14773]

def cProof236 : P :=
  (.hyp 1)

theorem cAccepted236 : checkTyped inferRule cData12788 cData14778 cData13125 cProof236 = true :=
  by decide +kernel

def cData14779 : Formula :=
  (.all .index (.ex (.list (.prod .scalar (.prod .scalar .scalar))) (.eq (.app (.snd (.snd (.snd (.snd (.bound 3))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))))

def cProof237 : P :=
  (.conjRight cData14779 cProof236)

theorem cAccepted237 : checkTyped inferRule cData12788 cData14778 cData13124 cProof237 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData12788 cData14778 cData13124 cData12866 cData14779 cProof236 (by rfl) cAccepted236)

def cData14780 : Formula :=
  (.conj (.eq (.fst (.bound 3)) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.bound 0)))) (.mul (.snd (.bound 1)) (.star (.snd (.bound 0))))))))))))) (.conj (.eq (.mul (.star (.fst (.snd (.bound 3)))) (.fst (.snd (.bound 3)))) .one) (.eq (.add (.mul (.star (.fst (.fst (.snd (.snd (.bound 3)))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.star (.snd (.fst (.snd (.snd (.bound 3)))))) (.snd (.fst (.snd (.snd (.bound 3))))))) .one)))

def cProof238 : P :=
  (.conjRight cData14780 cProof237)

theorem cAccepted238 : checkTyped inferRule cData12788 cData14778 cData13123 cProof238 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData12788 cData14778 cData13123 cData12912 cData14780 cProof237 (by rfl) cAccepted237)

def cData14781 : TypedFormula cData13012 :=
  (.eq cData13152 cData13048)

def cData14782 : TypedFormula cData13011 :=
  (.ex cData16 cData14781)

def cData14783 : TypedFormula cData12830 :=
  (.all cData8 cData14782)

def cData14784 : TypedTerm cData12830 cData7 :=
  (.fst cData12831)

def cData14785 : TypedTerm cData12915 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14786 : TypedTerm cData12915 cData4 :=
  .one

def cData14787 : TypedTerm cData12915 cData4 :=
  (.star cData12961)

def cData14788 : TypedTerm cData12915 cData4 :=
  (.mul cData12941 cData14787)

def cData14789 : TypedTerm cData12915 cData4 :=
  (.star cData12963)

def cData14790 : TypedTerm cData12915 cData4 :=
  (.mul cData12947 cData14789)

def cData14791 : TypedTerm cData12915 cData4 :=
  (.add cData14788 cData14790)

def cData14792 : TypedTerm cData12915 cData4 :=
  (.add cData14786 cData14791)

def cData14793 : TypedTerm cData12915 cData4 :=
  (.mul cData14792 cData14792)

def cData14794 : TypedTerm cData12915 cData4 :=
  (.mul cData14793 cData14792)

def cData14795 : TypedTerm cData12915 cData4 :=
  (.neg cData14791)

def cData14796 : TypedTerm cData12915 cData4 :=
  (.add cData14786 cData14795)

def cData14797 : TypedTerm cData12915 cData4 :=
  (.mul cData14796 cData14796)

def cData14798 : TypedTerm cData12915 cData4 :=
  (.mul cData14797 cData14796)

def cData14799 : TypedTerm cData12915 cData4 :=
  (.inv cData14798)

def cData14800 : TypedTerm cData12915 cData4 :=
  (.ite cData14785 cData14794 cData14799)

def cData14801 : TypedTerm cData12869 cData6 :=
  (.lam cData14800)

def cData14802 : TypedTerm cData12830 cData7 :=
  (.lam cData14801)

def cData14803 : TypedFormula cData12830 :=
  (.eq cData14784 cData14802)

def cData14804 : TypedTerm cData12830 cData4 :=
  (.star cData12851)

def cData14805 : TypedTerm cData12830 cData4 :=
  (.mul cData14804 cData12851)

def cData14806 : TypedTerm cData12830 cData4 :=
  .one

def cData14807 : TypedFormula cData12830 :=
  (.eq cData14805 cData14806)

def cData14808 : TypedTerm cData12830 cData4 :=
  (.mul cData12836 cData12835)

def cData14809 : TypedTerm cData12830 cData4 :=
  (.mul cData12841 cData12840)

def cData14810 : TypedTerm cData12830 cData4 :=
  (.add cData14808 cData14809)

def cData14811 : TypedFormula cData12830 :=
  (.eq cData14810 cData14806)

def cData14812 : TypedFormula cData12830 :=
  (.conj cData14807 cData14811)

def cData14813 : TypedFormula cData12830 :=
  (.conj cData14803 cData14812)

def cData14814 : TypedTerm cData12869 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData14815 : TypedTerm cData12869 cData11 :=
  (.snd cData14814)

def cData14816 : TypedTerm cData12869 cData10 :=
  (.snd cData14815)

def cData14817 : TypedTerm cData12869 cData5 :=
  (.fst cData14816)

def cData14818 : TypedTerm cData12869 cData4 :=
  (.fst cData14817)

def cData14819 : TypedTerm cData12869 cData4 :=
  (.star cData14818)

def cData14820 : TypedTerm cData12869 cData4 :=
  (.mul cData14819 cData12875)

def cData14821 : TypedTerm cData12869 cData4 :=
  (.snd cData14817)

def cData14822 : TypedTerm cData12869 cData4 :=
  (.star cData14821)

def cData14823 : TypedTerm cData12869 cData4 :=
  (.mul cData14822 cData12879)

def cData14824 : TypedTerm cData12869 cData4 :=
  (.add cData14820 cData14823)

def cData14825 : TypedTerm cData12869 cData4 :=
  .zero

def cData14826 : TypedFormula cData12869 :=
  (.eq cData14824 cData14825)

def cData14827 : TypedTerm cData12869 cData4 :=
  (.mul cData14818 cData12879)

def cData14828 : TypedTerm cData12869 cData4 :=
  (.mul cData14821 cData12875)

def cData14829 : TypedTerm cData12869 cData4 :=
  (.neg cData14828)

def cData14830 : TypedTerm cData12869 cData4 :=
  (.add cData14827 cData14829)

def cData14831 : TypedTerm cData12869 cData4 :=
  (.fst cData14815)

def cData14832 : TypedFormula cData12869 :=
  (.eq cData14830 cData14831)

def cData14833 : TypedFormula cData12869 :=
  (.conj cData14826 cData14832)

def cData14834 : TypedTerm cData12869 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData14835 : TypedTerm cData12869 cData7 :=
  (.fst cData14834)

def cData14836 : List Ty :=
  [cData5, cData5, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14837 : TypedTerm cData14836 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14838 : TypedTerm cData14836 cData7 :=
  (.fst cData14837)

def cData14839 : TypedTerm cData14836 cData11 :=
  (.snd cData14837)

def cData14840 : TypedTerm cData14836 cData10 :=
  (.snd cData14839)

def cData14841 : TypedTerm cData14836 cData5 :=
  (.fst cData14840)

def cData14842 : TypedTerm cData14836 cData4 :=
  (.fst cData14841)

def cData14843 : TypedTerm cData14836 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData14844 : TypedTerm cData14836 cData4 :=
  (.fst cData14843)

def cData14845 : TypedTerm cData14836 cData4 :=
  (.star cData14844)

def cData14846 : TypedTerm cData14836 cData4 :=
  (.mul cData14842 cData14845)

def cData14847 : TypedTerm cData14836 cData4 :=
  (.star cData14842)

def cData14848 : TypedTerm cData14836 cData4 :=
  (.mul cData14844 cData14847)

def cData14849 : TypedTerm cData14836 cData4 :=
  (.neg cData14848)

def cData14850 : TypedTerm cData14836 cData4 :=
  (.add cData14846 cData14849)

def cData14851 : TypedTerm cData14836 cData4 :=
  (.snd cData14841)

def cData14852 : TypedTerm cData14836 cData4 :=
  (.snd cData14843)

def cData14853 : TypedTerm cData14836 cData4 :=
  (.star cData14852)

def cData14854 : TypedTerm cData14836 cData4 :=
  (.mul cData14851 cData14853)

def cData14855 : TypedTerm cData14836 cData4 :=
  (.star cData14851)

def cData14856 : TypedTerm cData14836 cData4 :=
  (.mul cData14852 cData14855)

def cData14857 : TypedTerm cData14836 cData4 :=
  (.neg cData14856)

def cData14858 : TypedTerm cData14836 cData4 :=
  (.add cData14854 cData14857)

def cData14859 : TypedTerm cData14836 cData4 :=
  (.add cData14850 cData14858)

def cData14860 : TypedTerm cData14836 cData4 :=
  (.add cData14850 cData14859)

def cData14861 : TypedTerm cData14836 cData5 :=
  (.bound (.succ .zero))

def cData14862 : TypedTerm cData14836 cData4 :=
  (.fst cData14861)

def cData14863 : TypedTerm cData14836 cData4 :=
  (.mul cData14860 cData14862)

def cData14864 : TypedTerm cData14836 cData4 :=
  (.mul cData14842 cData14853)

def cData14865 : TypedTerm cData14836 cData4 :=
  (.mul cData14844 cData14855)

def cData14866 : TypedTerm cData14836 cData4 :=
  (.neg cData14865)

def cData14867 : TypedTerm cData14836 cData4 :=
  (.add cData14864 cData14866)

def cData14868 : TypedTerm cData14836 cData4 :=
  (.snd cData14861)

def cData14869 : TypedTerm cData14836 cData4 :=
  (.mul cData14867 cData14868)

def cData14870 : TypedTerm cData14836 cData4 :=
  (.add cData14863 cData14869)

def cData14871 : TypedTerm cData14836 cData4 :=
  (.mul cData14851 cData14845)

def cData14872 : TypedTerm cData14836 cData4 :=
  (.mul cData14852 cData14847)

def cData14873 : TypedTerm cData14836 cData4 :=
  (.neg cData14872)

def cData14874 : TypedTerm cData14836 cData4 :=
  (.add cData14871 cData14873)

def cData14875 : TypedTerm cData14836 cData4 :=
  (.mul cData14874 cData14862)

def cData14876 : TypedTerm cData14836 cData4 :=
  (.add cData14858 cData14859)

def cData14877 : TypedTerm cData14836 cData4 :=
  (.mul cData14876 cData14868)

def cData14878 : TypedTerm cData14836 cData4 :=
  (.add cData14875 cData14877)

def cData14879 : TypedTerm cData14836 cData5 :=
  (.pair cData14870 cData14878)

def cData14880 : TypedTerm cData14836 cData6 :=
  (.app cData14838 cData14879)

def cData14881 : TypedTerm cData14836 cData5 :=
  (.bound .zero)

def cData14882 : TypedTerm cData14836 cData4 :=
  (.fst cData14881)

def cData14883 : TypedTerm cData14836 cData4 :=
  (.mul cData14860 cData14882)

def cData14884 : TypedTerm cData14836 cData4 :=
  (.snd cData14881)

def cData14885 : TypedTerm cData14836 cData4 :=
  (.mul cData14867 cData14884)

def cData14886 : TypedTerm cData14836 cData4 :=
  (.add cData14883 cData14885)

def cData14887 : TypedTerm cData14836 cData4 :=
  (.mul cData14874 cData14882)

def cData14888 : TypedTerm cData14836 cData4 :=
  (.mul cData14876 cData14884)

def cData14889 : TypedTerm cData14836 cData4 :=
  (.add cData14887 cData14888)

def cData14890 : TypedTerm cData14836 cData5 :=
  (.pair cData14886 cData14889)

def cData14891 : TypedTerm cData14836 cData4 :=
  (.app cData14880 cData14890)

def cData14892 : TypedTerm cData12915 cData6 :=
  (.lam cData14891)

def cData14893 : TypedTerm cData12869 cData7 :=
  (.lam cData14892)

def cData14894 : TypedFormula cData12869 :=
  (.eq cData14835 cData14893)

def cData14895 : TypedTerm cData12869 cData12 :=
  (.snd cData14834)

def cData14896 : TypedTerm cData12869 cData7 :=
  (.fst cData14895)

def cData14897 : TypedFormula cData12869 :=
  (.eq cData14896 cData14835)

def cData14898 : TypedTerm cData12869 cData11 :=
  (.snd cData14895)

def cData14899 : TypedTerm cData12869 cData4 :=
  (.fst cData14898)

def cData14900 : TypedFormula cData12869 :=
  (.eq cData14899 cData14831)

def cData14901 : TypedTerm cData12869 cData10 :=
  (.snd cData14898)

def cData14902 : TypedTerm cData12869 cData5 :=
  (.fst cData14901)

def cData14903 : TypedTerm cData12869 cData4 :=
  (.mul cData14818 cData12876)

def cData14904 : TypedTerm cData12869 cData4 :=
  (.mul cData12875 cData14819)

def cData14905 : TypedTerm cData12869 cData4 :=
  (.neg cData14904)

def cData14906 : TypedTerm cData12869 cData4 :=
  (.add cData14903 cData14905)

def cData14907 : TypedTerm cData12869 cData4 :=
  (.mul cData14821 cData12880)

def cData14908 : TypedTerm cData12869 cData4 :=
  (.mul cData12879 cData14822)

def cData14909 : TypedTerm cData12869 cData4 :=
  (.neg cData14908)

def cData14910 : TypedTerm cData12869 cData4 :=
  (.add cData14907 cData14909)

def cData14911 : TypedTerm cData12869 cData4 :=
  (.add cData14906 cData14910)

def cData14912 : TypedTerm cData12869 cData4 :=
  (.add cData14906 cData14911)

def cData14913 : TypedTerm cData12869 cData4 :=
  (.mul cData14912 cData14818)

def cData14914 : TypedTerm cData12869 cData4 :=
  (.mul cData14818 cData12880)

def cData14915 : TypedTerm cData12869 cData4 :=
  (.mul cData12875 cData14822)

def cData14916 : TypedTerm cData12869 cData4 :=
  (.neg cData14915)

def cData14917 : TypedTerm cData12869 cData4 :=
  (.add cData14914 cData14916)

def cData14918 : TypedTerm cData12869 cData4 :=
  (.mul cData14917 cData14821)

def cData14919 : TypedTerm cData12869 cData4 :=
  (.add cData14913 cData14918)

def cData14920 : TypedTerm cData12869 cData4 :=
  (.mul cData14821 cData12876)

def cData14921 : TypedTerm cData12869 cData4 :=
  (.mul cData12879 cData14819)

def cData14922 : TypedTerm cData12869 cData4 :=
  (.neg cData14921)

def cData14923 : TypedTerm cData12869 cData4 :=
  (.add cData14920 cData14922)

def cData14924 : TypedTerm cData12869 cData4 :=
  (.mul cData14923 cData14818)

def cData14925 : TypedTerm cData12869 cData4 :=
  (.add cData14910 cData14911)

def cData14926 : TypedTerm cData12869 cData4 :=
  (.mul cData14925 cData14821)

def cData14927 : TypedTerm cData12869 cData4 :=
  (.add cData14924 cData14926)

def cData14928 : TypedTerm cData12869 cData5 :=
  (.pair cData14919 cData14927)

def cData14929 : TypedFormula cData12869 :=
  (.eq cData14902 cData14928)

def cData14930 : List Ty :=
  [cData8, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14931 : List Ty :=
  [cData16, cData8, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14932 : TypedTerm cData14931 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData14933 : TypedTerm cData14931 cData11 :=
  (.snd cData14932)

def cData14934 : TypedTerm cData14931 cData10 :=
  (.snd cData14933)

def cData14935 : TypedTerm cData14931 cData9 :=
  (.snd cData14934)

def cData14936 : TypedTerm cData14931 cData8 :=
  (.bound (.succ .zero))

def cData14937 : TypedTerm cData14931 cData6 :=
  (.app cData14935 cData14936)

def cData14938 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14939 : TypedTerm cData14938 cData16 :=
  (.bound (.succ .zero))

def cData14940 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData105, cData105, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData14941 : TypedTerm cData14940 cData15 :=
  (.bound .zero)

def cData14942 : TypedTerm cData14940 cData4 :=
  (.fst cData14941)

def cData14943 : TypedTerm cData14940 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData14944 : TypedTerm cData14940 cData4 :=
  .one

def cData14945 : TypedTerm cData14940 cData5 :=
  (.bound (.succ .zero))

def cData14946 : TypedTerm cData14940 cData4 :=
  (.fst cData14945)

def cData14947 : TypedTerm cData14940 cData5 :=
  (.snd cData14941)

def cData14948 : TypedTerm cData14940 cData4 :=
  (.fst cData14947)

def cData14949 : TypedTerm cData14940 cData4 :=
  (.star cData14948)

def cData14950 : TypedTerm cData14940 cData4 :=
  (.mul cData14946 cData14949)

def cData14951 : TypedTerm cData14940 cData4 :=
  (.snd cData14945)

def cData14952 : TypedTerm cData14940 cData4 :=
  (.snd cData14947)

def cData14953 : TypedTerm cData14940 cData4 :=
  (.star cData14952)

def cData14954 : TypedTerm cData14940 cData4 :=
  (.mul cData14951 cData14953)

def cData14955 : TypedTerm cData14940 cData4 :=
  (.add cData14950 cData14954)

def cData14956 : TypedTerm cData14940 cData4 :=
  (.add cData14944 cData14955)

def cData14957 : TypedTerm cData14940 cData4 :=
  (.mul cData14956 cData14956)

def cData14958 : TypedTerm cData14940 cData4 :=
  (.mul cData14957 cData14956)

def cData14959 : TypedTerm cData14940 cData4 :=
  (.neg cData14955)

def cData14960 : TypedTerm cData14940 cData4 :=
  (.add cData14944 cData14959)

def cData14961 : TypedTerm cData14940 cData4 :=
  (.mul cData14960 cData14960)

def cData14962 : TypedTerm cData14940 cData4 :=
  (.mul cData14961 cData14960)

def cData14963 : TypedTerm cData14940 cData4 :=
  (.inv cData14962)

def cData14964 : TypedTerm cData14940 cData4 :=
  (.ite cData14943 cData14958 cData14963)

def cData14965 : TypedTerm cData14940 cData4 :=
  (.mul cData14942 cData14964)

def cData14966 : TypedTerm cData14938 cData4 :=
  (.sum cData14939 cData14965)

def cData14967 : TypedTerm cData14931 cData6 :=
  (.lam cData14966)

def cData14968 : TypedFormula cData14931 :=
  (.eq cData14937 cData14967)

def cData14969 : TypedTerm cData14931 cData105 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData14970 : TypedTerm cData14931 cData12 :=
  (.snd cData14969)

def cData14971 : TypedTerm cData14931 cData11 :=
  (.snd cData14970)

def cData14972 : TypedTerm cData14931 cData10 :=
  (.snd cData14971)

def cData14973 : TypedTerm cData14931 cData9 :=
  (.snd cData14972)

def cData14974 : TypedTerm cData14931 cData6 :=
  (.app cData14973 cData14936)

def cData14975 : TypedTerm cData14940 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData14976 : TypedTerm cData14940 cData11 :=
  (.snd cData14975)

def cData14977 : TypedTerm cData14940 cData10 :=
  (.snd cData14976)

def cData14978 : TypedTerm cData14940 cData5 :=
  (.fst cData14977)

def cData14979 : TypedTerm cData14940 cData4 :=
  (.fst cData14978)

def cData14980 : TypedTerm cData14940 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData14981 : TypedTerm cData14940 cData4 :=
  (.fst cData14980)

def cData14982 : TypedTerm cData14940 cData4 :=
  (.star cData14981)

def cData14983 : TypedTerm cData14940 cData4 :=
  (.mul cData14979 cData14982)

def cData14984 : TypedTerm cData14940 cData4 :=
  (.star cData14979)

def cData14985 : TypedTerm cData14940 cData4 :=
  (.mul cData14981 cData14984)

def cData14986 : TypedTerm cData14940 cData4 :=
  (.neg cData14985)

def cData14987 : TypedTerm cData14940 cData4 :=
  (.add cData14983 cData14986)

def cData14988 : TypedTerm cData14940 cData4 :=
  (.snd cData14978)

def cData14989 : TypedTerm cData14940 cData4 :=
  (.snd cData14980)

def cData14990 : TypedTerm cData14940 cData4 :=
  (.star cData14989)

def cData14991 : TypedTerm cData14940 cData4 :=
  (.mul cData14988 cData14990)

def cData14992 : TypedTerm cData14940 cData4 :=
  (.star cData14988)

def cData14993 : TypedTerm cData14940 cData4 :=
  (.mul cData14989 cData14992)

def cData14994 : TypedTerm cData14940 cData4 :=
  (.neg cData14993)

def cData14995 : TypedTerm cData14940 cData4 :=
  (.add cData14991 cData14994)

def cData14996 : TypedTerm cData14940 cData4 :=
  (.add cData14987 cData14995)

def cData14997 : TypedTerm cData14940 cData4 :=
  (.add cData14987 cData14996)

def cData14998 : TypedTerm cData14940 cData4 :=
  (.mul cData14997 cData14948)

def cData14999 : TypedTerm cData14940 cData4 :=
  (.mul cData14979 cData14990)

def cData15000 : TypedTerm cData14940 cData4 :=
  (.mul cData14981 cData14992)

def cData15001 : TypedTerm cData14940 cData4 :=
  (.neg cData15000)

def cData15002 : TypedTerm cData14940 cData4 :=
  (.add cData14999 cData15001)

def cData15003 : TypedTerm cData14940 cData4 :=
  (.mul cData15002 cData14952)

def cData15004 : TypedTerm cData14940 cData4 :=
  (.add cData14998 cData15003)

def cData15005 : TypedTerm cData14940 cData4 :=
  (.mul cData14988 cData14982)

def cData15006 : TypedTerm cData14940 cData4 :=
  (.mul cData14989 cData14984)

def cData15007 : TypedTerm cData14940 cData4 :=
  (.neg cData15006)

def cData15008 : TypedTerm cData14940 cData4 :=
  (.add cData15005 cData15007)

def cData15009 : TypedTerm cData14940 cData4 :=
  (.mul cData15008 cData14948)

def cData15010 : TypedTerm cData14940 cData4 :=
  (.add cData14995 cData14996)

def cData15011 : TypedTerm cData14940 cData4 :=
  (.mul cData15010 cData14952)

def cData15012 : TypedTerm cData14940 cData4 :=
  (.add cData15009 cData15011)

def cData15013 : TypedTerm cData14940 cData5 :=
  (.pair cData15004 cData15012)

def cData15014 : TypedTerm cData14940 cData4 :=
  (.fst cData15013)

def cData15015 : TypedTerm cData14940 cData4 :=
  (.star cData15014)

def cData15016 : TypedTerm cData14940 cData4 :=
  (.mul cData14946 cData15015)

def cData15017 : TypedTerm cData14940 cData4 :=
  (.snd cData15013)

def cData15018 : TypedTerm cData14940 cData4 :=
  (.star cData15017)

def cData15019 : TypedTerm cData14940 cData4 :=
  (.mul cData14951 cData15018)

def cData15020 : TypedTerm cData14940 cData4 :=
  (.add cData15016 cData15019)

def cData15021 : TypedTerm cData14940 cData4 :=
  (.add cData14944 cData15020)

def cData15022 : TypedTerm cData14940 cData4 :=
  (.mul cData15021 cData15021)

def cData15023 : TypedTerm cData14940 cData4 :=
  (.mul cData15022 cData15021)

def cData15024 : TypedTerm cData14940 cData4 :=
  (.neg cData15020)

def cData15025 : TypedTerm cData14940 cData4 :=
  (.add cData14944 cData15024)

def cData15026 : TypedTerm cData14940 cData4 :=
  (.mul cData15025 cData15025)

def cData15027 : TypedTerm cData14940 cData4 :=
  (.mul cData15026 cData15025)

def cData15028 : TypedTerm cData14940 cData4 :=
  (.inv cData15027)

def cData15029 : TypedTerm cData14940 cData4 :=
  (.ite cData14943 cData15023 cData15028)

def cData15030 : TypedTerm cData14940 cData4 :=
  (.mul cData14942 cData15029)

def cData15031 : TypedTerm cData14938 cData4 :=
  (.sum cData14939 cData15030)

def cData15032 : TypedTerm cData14931 cData6 :=
  (.lam cData15031)

def cData15033 : TypedFormula cData14931 :=
  (.eq cData14974 cData15032)

def cData15034 : TypedFormula cData14931 :=
  (.imp cData14968 cData15033)

def cData15035 : TypedFormula cData14930 :=
  (.all cData16 cData15034)

def cData15036 : TypedFormula cData12869 :=
  (.all cData8 cData15035)

def cData15037 : TypedFormula cData12869 :=
  (.conj cData14929 cData15036)

def cData15038 : TypedFormula cData12869 :=
  (.conj cData14900 cData15037)

def cData15039 : TypedFormula cData12869 :=
  (.conj cData14897 cData15038)

def cData15040 : TypedFormula cData12869 :=
  (.conj cData14894 cData15039)

def cData15041 : TypedFormula cData12869 :=
  (.conj cData14833 cData15040)

def cData15042 : TypedFormula cData12830 :=
  (.ex cData5 cData15041)

def cData15043 : TypedFormula cData12830 :=
  (.conj cData14813 cData15042)

def cData15044 : TypedFormula cData12830 :=
  (.conj cData14783 cData15043)

def cData15045 : TypedFormula cData13012 :=
  (.eq cData13055 cData13048)

def cData15046 : TypedFormula cData13011 :=
  (.ex cData16 cData15045)

def cData15047 : TypedFormula cData12830 :=
  (.all cData8 cData15046)

def cData15048 : TypedTerm cData12869 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData15049 : TypedTerm cData12869 cData7 :=
  (.fst cData15048)

def cData15050 : TypedFormula cData12869 :=
  (.eq cData15049 cData14893)

def cData15051 : TypedTerm cData12869 cData12 :=
  (.snd cData15048)

def cData15052 : TypedTerm cData12869 cData7 :=
  (.fst cData15051)

def cData15053 : TypedFormula cData12869 :=
  (.eq cData15052 cData15049)

def cData15054 : TypedTerm cData12869 cData11 :=
  (.snd cData15051)

def cData15055 : TypedTerm cData12869 cData4 :=
  (.fst cData15054)

def cData15056 : TypedFormula cData12869 :=
  (.eq cData15055 cData14831)

def cData15057 : TypedTerm cData12869 cData10 :=
  (.snd cData15054)

def cData15058 : TypedTerm cData12869 cData5 :=
  (.fst cData15057)

def cData15059 : TypedFormula cData12869 :=
  (.eq cData15058 cData14928)

def cData15060 : TypedTerm cData14931 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData15061 : TypedTerm cData14931 cData12 :=
  (.snd cData15060)

def cData15062 : TypedTerm cData14931 cData11 :=
  (.snd cData15061)

def cData15063 : TypedTerm cData14931 cData10 :=
  (.snd cData15062)

def cData15064 : TypedTerm cData14931 cData9 :=
  (.snd cData15063)

def cData15065 : TypedTerm cData14931 cData6 :=
  (.app cData15064 cData14936)

def cData15066 : TypedFormula cData14931 :=
  (.eq cData15065 cData15032)

def cData15067 : TypedFormula cData14931 :=
  (.imp cData14968 cData15066)

def cData15068 : TypedFormula cData14930 :=
  (.all cData16 cData15067)

def cData15069 : TypedFormula cData12869 :=
  (.all cData8 cData15068)

def cData15070 : TypedFormula cData12869 :=
  (.conj cData15059 cData15069)

def cData15071 : TypedFormula cData12869 :=
  (.conj cData15056 cData15070)

def cData15072 : TypedFormula cData12869 :=
  (.conj cData15053 cData15071)

def cData15073 : TypedFormula cData12869 :=
  (.conj cData15050 cData15072)

def cData15074 : TypedFormula cData12869 :=
  (.conj cData14833 cData15073)

def cData15075 : TypedFormula cData12830 :=
  (.ex cData5 cData15074)

def cData15076 : TypedFormula cData12830 :=
  (.conj cData14813 cData15075)

def cData15077 : TypedFormula cData12830 :=
  (.conj cData15047 cData15076)

def cData15078 : TypedTerm cData12869 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData15079 : TypedFormula cData12869 :=
  (.eq cData12874 cData15078)

def cData15080 : TypedFormula cData12869 :=
  (.imp cData14833 cData15079)

def cData15081 : TypedFormula cData12830 :=
  (.all cData5 cData15080)

def cData15082 : TypedFormula cData13011 :=
  (.ex cData16 cData13049)

def cData15083 : TypedFormula cData12830 :=
  (.all cData8 cData15082)

def cData15084 : TypedFormula cData13012 :=
  (.eq cData14680 cData14673)

def cData15085 : TypedFormula cData13011 :=
  (.ex cData16 cData15084)

def cData15086 : TypedFormula cData12830 :=
  (.all cData8 cData15085)

def cData15087 : TypedTerm cData12830 cData7 :=
  (.fst cData14561)

def cData15088 : TypedTerm cData12915 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData15089 : TypedTerm cData12915 cData4 :=
  (.ite cData15088 cData14794 cData14799)

def cData15090 : TypedTerm cData12869 cData6 :=
  (.lam cData15089)

def cData15091 : TypedTerm cData12830 cData7 :=
  (.lam cData15090)

def cData15092 : TypedFormula cData12830 :=
  (.eq cData15087 cData15091)

def cData15093 : TypedTerm cData12830 cData4 :=
  (.star cData14577)

def cData15094 : TypedTerm cData12830 cData4 :=
  (.mul cData15093 cData14577)

def cData15095 : TypedFormula cData12830 :=
  (.eq cData15094 cData14806)

def cData15096 : TypedTerm cData12830 cData4 :=
  (.mul cData14566 cData14565)

def cData15097 : TypedTerm cData12830 cData4 :=
  (.mul cData14569 cData14568)

def cData15098 : TypedTerm cData12830 cData4 :=
  (.add cData15096 cData15097)

def cData15099 : TypedFormula cData12830 :=
  (.eq cData15098 cData14806)

def cData15100 : TypedFormula cData12830 :=
  (.conj cData15095 cData15099)

def cData15101 : TypedFormula cData12830 :=
  (.conj cData15092 cData15100)

def cData15102 : TypedTerm cData12869 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData15103 : TypedTerm cData12869 cData11 :=
  (.snd cData15102)

def cData15104 : TypedTerm cData12869 cData10 :=
  (.snd cData15103)

def cData15105 : TypedTerm cData12869 cData5 :=
  (.fst cData15104)

def cData15106 : TypedTerm cData12869 cData4 :=
  (.fst cData15105)

def cData15107 : TypedTerm cData12869 cData4 :=
  (.star cData15106)

def cData15108 : TypedTerm cData12869 cData4 :=
  (.mul cData15107 cData12875)

def cData15109 : TypedTerm cData12869 cData4 :=
  (.snd cData15105)

def cData15110 : TypedTerm cData12869 cData4 :=
  (.star cData15109)

def cData15111 : TypedTerm cData12869 cData4 :=
  (.mul cData15110 cData12879)

def cData15112 : TypedTerm cData12869 cData4 :=
  (.add cData15108 cData15111)

def cData15113 : TypedFormula cData12869 :=
  (.eq cData15112 cData14825)

def cData15114 : TypedTerm cData12869 cData4 :=
  (.mul cData15106 cData12879)

def cData15115 : TypedTerm cData12869 cData4 :=
  (.mul cData15109 cData12875)

def cData15116 : TypedTerm cData12869 cData4 :=
  (.neg cData15115)

def cData15117 : TypedTerm cData12869 cData4 :=
  (.add cData15114 cData15116)

def cData15118 : TypedTerm cData12869 cData4 :=
  (.fst cData15103)

def cData15119 : TypedFormula cData12869 :=
  (.eq cData15117 cData15118)

def cData15120 : TypedFormula cData12869 :=
  (.conj cData15113 cData15119)

def cData15121 : TypedTerm cData12869 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData15122 : TypedTerm cData12869 cData7 :=
  (.fst cData15121)

def cData15123 : TypedTerm cData14836 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData15124 : TypedTerm cData14836 cData7 :=
  (.fst cData15123)

def cData15125 : TypedTerm cData14836 cData11 :=
  (.snd cData15123)

def cData15126 : TypedTerm cData14836 cData10 :=
  (.snd cData15125)

def cData15127 : TypedTerm cData14836 cData5 :=
  (.fst cData15126)

def cData15128 : TypedTerm cData14836 cData4 :=
  (.fst cData15127)

def cData15129 : TypedTerm cData14836 cData4 :=
  (.mul cData15128 cData14845)

def cData15130 : TypedTerm cData14836 cData4 :=
  (.star cData15128)

def cData15131 : TypedTerm cData14836 cData4 :=
  (.mul cData14844 cData15130)

def cData15132 : TypedTerm cData14836 cData4 :=
  (.neg cData15131)

def cData15133 : TypedTerm cData14836 cData4 :=
  (.add cData15129 cData15132)

def cData15134 : TypedTerm cData14836 cData4 :=
  (.snd cData15127)

def cData15135 : TypedTerm cData14836 cData4 :=
  (.mul cData15134 cData14853)

def cData15136 : TypedTerm cData14836 cData4 :=
  (.star cData15134)

def cData15137 : TypedTerm cData14836 cData4 :=
  (.mul cData14852 cData15136)

def cData15138 : TypedTerm cData14836 cData4 :=
  (.neg cData15137)

def cData15139 : TypedTerm cData14836 cData4 :=
  (.add cData15135 cData15138)

def cData15140 : TypedTerm cData14836 cData4 :=
  (.add cData15133 cData15139)

def cData15141 : TypedTerm cData14836 cData4 :=
  (.add cData15133 cData15140)

def cData15142 : TypedTerm cData14836 cData4 :=
  (.mul cData15141 cData14862)

def cData15143 : TypedTerm cData14836 cData4 :=
  (.mul cData15128 cData14853)

def cData15144 : TypedTerm cData14836 cData4 :=
  (.mul cData14844 cData15136)

def cData15145 : TypedTerm cData14836 cData4 :=
  (.neg cData15144)

def cData15146 : TypedTerm cData14836 cData4 :=
  (.add cData15143 cData15145)

def cData15147 : TypedTerm cData14836 cData4 :=
  (.mul cData15146 cData14868)

def cData15148 : TypedTerm cData14836 cData4 :=
  (.add cData15142 cData15147)

def cData15149 : TypedTerm cData14836 cData4 :=
  (.mul cData15134 cData14845)

def cData15150 : TypedTerm cData14836 cData4 :=
  (.mul cData14852 cData15130)

def cData15151 : TypedTerm cData14836 cData4 :=
  (.neg cData15150)

def cData15152 : TypedTerm cData14836 cData4 :=
  (.add cData15149 cData15151)

def cData15153 : TypedTerm cData14836 cData4 :=
  (.mul cData15152 cData14862)

def cData15154 : TypedTerm cData14836 cData4 :=
  (.add cData15139 cData15140)

def cData15155 : TypedTerm cData14836 cData4 :=
  (.mul cData15154 cData14868)

def cData15156 : TypedTerm cData14836 cData4 :=
  (.add cData15153 cData15155)

def cData15157 : TypedTerm cData14836 cData5 :=
  (.pair cData15148 cData15156)

def cData15158 : TypedTerm cData14836 cData6 :=
  (.app cData15124 cData15157)

def cData15159 : TypedTerm cData14836 cData4 :=
  (.mul cData15141 cData14882)

def cData15160 : TypedTerm cData14836 cData4 :=
  (.mul cData15146 cData14884)

def cData15161 : TypedTerm cData14836 cData4 :=
  (.add cData15159 cData15160)

def cData15162 : TypedTerm cData14836 cData4 :=
  (.mul cData15152 cData14882)

def cData15163 : TypedTerm cData14836 cData4 :=
  (.mul cData15154 cData14884)

def cData15164 : TypedTerm cData14836 cData4 :=
  (.add cData15162 cData15163)

def cData15165 : TypedTerm cData14836 cData5 :=
  (.pair cData15161 cData15164)

def cData15166 : TypedTerm cData14836 cData4 :=
  (.app cData15158 cData15165)

def cData15167 : TypedTerm cData12915 cData6 :=
  (.lam cData15166)

def cData15168 : TypedTerm cData12869 cData7 :=
  (.lam cData15167)

def cData15169 : TypedFormula cData12869 :=
  (.eq cData15122 cData15168)

def cData15170 : TypedTerm cData12869 cData12 :=
  (.snd cData15121)

def cData15171 : TypedTerm cData12869 cData7 :=
  (.fst cData15170)

def cData15172 : TypedFormula cData12869 :=
  (.eq cData15171 cData15122)

def cData15173 : TypedTerm cData12869 cData11 :=
  (.snd cData15170)

def cData15174 : TypedTerm cData12869 cData4 :=
  (.fst cData15173)

def cData15175 : TypedFormula cData12869 :=
  (.eq cData15174 cData15118)

def cData15176 : TypedTerm cData12869 cData10 :=
  (.snd cData15173)

def cData15177 : TypedTerm cData12869 cData5 :=
  (.fst cData15176)

def cData15178 : TypedTerm cData12869 cData4 :=
  (.mul cData15106 cData12876)

def cData15179 : TypedTerm cData12869 cData4 :=
  (.mul cData12875 cData15107)

def cData15180 : TypedTerm cData12869 cData4 :=
  (.neg cData15179)

def cData15181 : TypedTerm cData12869 cData4 :=
  (.add cData15178 cData15180)

def cData15182 : TypedTerm cData12869 cData4 :=
  (.mul cData15109 cData12880)

def cData15183 : TypedTerm cData12869 cData4 :=
  (.mul cData12879 cData15110)

def cData15184 : TypedTerm cData12869 cData4 :=
  (.neg cData15183)

def cData15185 : TypedTerm cData12869 cData4 :=
  (.add cData15182 cData15184)

def cData15186 : TypedTerm cData12869 cData4 :=
  (.add cData15181 cData15185)

def cData15187 : TypedTerm cData12869 cData4 :=
  (.add cData15181 cData15186)

def cData15188 : TypedTerm cData12869 cData4 :=
  (.mul cData15187 cData15106)

def cData15189 : TypedTerm cData12869 cData4 :=
  (.mul cData15106 cData12880)

def cData15190 : TypedTerm cData12869 cData4 :=
  (.mul cData12875 cData15110)

def cData15191 : TypedTerm cData12869 cData4 :=
  (.neg cData15190)

def cData15192 : TypedTerm cData12869 cData4 :=
  (.add cData15189 cData15191)

def cData15193 : TypedTerm cData12869 cData4 :=
  (.mul cData15192 cData15109)

def cData15194 : TypedTerm cData12869 cData4 :=
  (.add cData15188 cData15193)

def cData15195 : TypedTerm cData12869 cData4 :=
  (.mul cData15109 cData12876)

def cData15196 : TypedTerm cData12869 cData4 :=
  (.mul cData12879 cData15107)

def cData15197 : TypedTerm cData12869 cData4 :=
  (.neg cData15196)

def cData15198 : TypedTerm cData12869 cData4 :=
  (.add cData15195 cData15197)

def cData15199 : TypedTerm cData12869 cData4 :=
  (.mul cData15198 cData15106)

def cData15200 : TypedTerm cData12869 cData4 :=
  (.add cData15185 cData15186)

def cData15201 : TypedTerm cData12869 cData4 :=
  (.mul cData15200 cData15109)

def cData15202 : TypedTerm cData12869 cData4 :=
  (.add cData15199 cData15201)

def cData15203 : TypedTerm cData12869 cData5 :=
  (.pair cData15194 cData15202)

def cData15204 : TypedFormula cData12869 :=
  (.eq cData15177 cData15203)

def cData15205 : TypedTerm cData14931 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData15206 : TypedTerm cData14931 cData11 :=
  (.snd cData15205)

def cData15207 : TypedTerm cData14931 cData10 :=
  (.snd cData15206)

def cData15208 : TypedTerm cData14931 cData9 :=
  (.snd cData15207)

def cData15209 : TypedTerm cData14931 cData6 :=
  (.app cData15208 cData14936)

def cData15210 : TypedTerm cData14940 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData15211 : TypedTerm cData14940 cData4 :=
  (.ite cData15210 cData14958 cData14963)

def cData15212 : TypedTerm cData14940 cData4 :=
  (.mul cData14942 cData15211)

def cData15213 : TypedTerm cData14938 cData4 :=
  (.sum cData14939 cData15212)

def cData15214 : TypedTerm cData14931 cData6 :=
  (.lam cData15213)

def cData15215 : TypedFormula cData14931 :=
  (.eq cData15209 cData15214)

def cData15216 : TypedTerm cData14931 cData105 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData15217 : TypedTerm cData14931 cData12 :=
  (.snd cData15216)

def cData15218 : TypedTerm cData14931 cData11 :=
  (.snd cData15217)

def cData15219 : TypedTerm cData14931 cData10 :=
  (.snd cData15218)

def cData15220 : TypedTerm cData14931 cData9 :=
  (.snd cData15219)

def cData15221 : TypedTerm cData14931 cData6 :=
  (.app cData15220 cData14936)

def cData15222 : TypedTerm cData14940 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData15223 : TypedTerm cData14940 cData11 :=
  (.snd cData15222)

def cData15224 : TypedTerm cData14940 cData10 :=
  (.snd cData15223)

def cData15225 : TypedTerm cData14940 cData5 :=
  (.fst cData15224)

def cData15226 : TypedTerm cData14940 cData4 :=
  (.fst cData15225)

def cData15227 : TypedTerm cData14940 cData4 :=
  (.mul cData15226 cData14982)

def cData15228 : TypedTerm cData14940 cData4 :=
  (.star cData15226)

def cData15229 : TypedTerm cData14940 cData4 :=
  (.mul cData14981 cData15228)

def cData15230 : TypedTerm cData14940 cData4 :=
  (.neg cData15229)

def cData15231 : TypedTerm cData14940 cData4 :=
  (.add cData15227 cData15230)

def cData15232 : TypedTerm cData14940 cData4 :=
  (.snd cData15225)

def cData15233 : TypedTerm cData14940 cData4 :=
  (.mul cData15232 cData14990)

def cData15234 : TypedTerm cData14940 cData4 :=
  (.star cData15232)

def cData15235 : TypedTerm cData14940 cData4 :=
  (.mul cData14989 cData15234)

def cData15236 : TypedTerm cData14940 cData4 :=
  (.neg cData15235)

def cData15237 : TypedTerm cData14940 cData4 :=
  (.add cData15233 cData15236)

def cData15238 : TypedTerm cData14940 cData4 :=
  (.add cData15231 cData15237)

def cData15239 : TypedTerm cData14940 cData4 :=
  (.add cData15231 cData15238)

def cData15240 : TypedTerm cData14940 cData4 :=
  (.mul cData15239 cData14948)

def cData15241 : TypedTerm cData14940 cData4 :=
  (.mul cData15226 cData14990)

def cData15242 : TypedTerm cData14940 cData4 :=
  (.mul cData14981 cData15234)

def cData15243 : TypedTerm cData14940 cData4 :=
  (.neg cData15242)

def cData15244 : TypedTerm cData14940 cData4 :=
  (.add cData15241 cData15243)

def cData15245 : TypedTerm cData14940 cData4 :=
  (.mul cData15244 cData14952)

def cData15246 : TypedTerm cData14940 cData4 :=
  (.add cData15240 cData15245)

def cData15247 : TypedTerm cData14940 cData4 :=
  (.mul cData15232 cData14982)

def cData15248 : TypedTerm cData14940 cData4 :=
  (.mul cData14989 cData15228)

def cData15249 : TypedTerm cData14940 cData4 :=
  (.neg cData15248)

def cData15250 : TypedTerm cData14940 cData4 :=
  (.add cData15247 cData15249)

def cData15251 : TypedTerm cData14940 cData4 :=
  (.mul cData15250 cData14948)

def cData15252 : TypedTerm cData14940 cData4 :=
  (.add cData15237 cData15238)

def cData15253 : TypedTerm cData14940 cData4 :=
  (.mul cData15252 cData14952)

def cData15254 : TypedTerm cData14940 cData4 :=
  (.add cData15251 cData15253)

def cData15255 : TypedTerm cData14940 cData5 :=
  (.pair cData15246 cData15254)

def cData15256 : TypedTerm cData14940 cData4 :=
  (.fst cData15255)

def cData15257 : TypedTerm cData14940 cData4 :=
  (.star cData15256)

def cData15258 : TypedTerm cData14940 cData4 :=
  (.mul cData14946 cData15257)

def cData15259 : TypedTerm cData14940 cData4 :=
  (.snd cData15255)

def cData15260 : TypedTerm cData14940 cData4 :=
  (.star cData15259)

def cData15261 : TypedTerm cData14940 cData4 :=
  (.mul cData14951 cData15260)

def cData15262 : TypedTerm cData14940 cData4 :=
  (.add cData15258 cData15261)

def cData15263 : TypedTerm cData14940 cData4 :=
  (.add cData14944 cData15262)

def cData15264 : TypedTerm cData14940 cData4 :=
  (.mul cData15263 cData15263)

def cData15265 : TypedTerm cData14940 cData4 :=
  (.mul cData15264 cData15263)

def cData15266 : TypedTerm cData14940 cData4 :=
  (.neg cData15262)

def cData15267 : TypedTerm cData14940 cData4 :=
  (.add cData14944 cData15266)

def cData15268 : TypedTerm cData14940 cData4 :=
  (.mul cData15267 cData15267)

def cData15269 : TypedTerm cData14940 cData4 :=
  (.mul cData15268 cData15267)

def cData15270 : TypedTerm cData14940 cData4 :=
  (.inv cData15269)

def cData15271 : TypedTerm cData14940 cData4 :=
  (.ite cData15210 cData15265 cData15270)

def cData15272 : TypedTerm cData14940 cData4 :=
  (.mul cData14942 cData15271)

def cData15273 : TypedTerm cData14938 cData4 :=
  (.sum cData14939 cData15272)

def cData15274 : TypedTerm cData14931 cData6 :=
  (.lam cData15273)

def cData15275 : TypedFormula cData14931 :=
  (.eq cData15221 cData15274)

def cData15276 : TypedFormula cData14931 :=
  (.imp cData15215 cData15275)

def cData15277 : TypedFormula cData14930 :=
  (.all cData16 cData15276)

def cData15278 : TypedFormula cData12869 :=
  (.all cData8 cData15277)

def cData15279 : TypedFormula cData12869 :=
  (.conj cData15204 cData15278)

def cData15280 : TypedFormula cData12869 :=
  (.conj cData15175 cData15279)

def cData15281 : TypedFormula cData12869 :=
  (.conj cData15172 cData15280)

def cData15282 : TypedFormula cData12869 :=
  (.conj cData15169 cData15281)

def cData15283 : TypedFormula cData12869 :=
  (.conj cData15120 cData15282)

def cData15284 : TypedFormula cData12830 :=
  (.ex cData5 cData15283)

def cData15285 : TypedFormula cData12830 :=
  (.conj cData15101 cData15284)

def cData15286 : TypedFormula cData12830 :=
  (.conj cData15086 cData15285)

def cData15287 : TypedTerm cData12830 cData4 :=
  (.fst cData14760)

def cData15288 : TypedTerm cData12830 cData4 :=
  (.mul cData14566 cData15287)

def cData15289 : TypedTerm cData12830 cData4 :=
  (.snd cData14760)

def cData15290 : TypedTerm cData12830 cData4 :=
  (.mul cData14569 cData15289)

def cData15291 : TypedTerm cData12830 cData4 :=
  (.add cData15288 cData15290)

def cData15292 : TypedFormula cData12830 :=
  (.eq cData15291 cData12845)

def cData15293 : TypedTerm cData12830 cData4 :=
  (.mul cData14565 cData15289)

def cData15294 : TypedTerm cData12830 cData4 :=
  (.mul cData14568 cData15287)

def cData15295 : TypedTerm cData12830 cData4 :=
  (.neg cData15294)

def cData15296 : TypedTerm cData12830 cData4 :=
  (.add cData15293 cData15295)

def cData15297 : TypedFormula cData12830 :=
  (.eq cData15296 cData14577)

def cData15298 : TypedFormula cData12830 :=
  (.conj cData15292 cData15297)

def cData15299 : TypedTerm cData12869 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData15300 : TypedFormula cData12869 :=
  (.eq cData12874 cData15299)

def cData15301 : TypedFormula cData12869 :=
  (.imp cData15120 cData15300)

def cData15302 : TypedFormula cData12830 :=
  (.all cData5 cData15301)

def cData15303 : TypedFormula cData12830 :=
  (.conj cData15298 cData15302)

def cData15304 : TypedFormula cData13011 :=
  (.ex cData16 cData14674)

def cData15305 : TypedFormula cData12830 :=
  (.all cData8 cData15304)

def cData15306 : TypedFormula cData12830 :=
  (.conj cData15305 cData15101)

def cData15307 : List (TypedFormula cData12830) :=
  [cData13122, cData15044, cData15077, cData15081, cData15083, cData15286, cData15303, cData15306]

def cData15308 : TypedFormula cData12830 :=
  (.eq cData12913 cData13135)

def cProof239 : P :=
  (.hyp 1)

theorem cAccepted239 : checkTyped inferRule cData12830 cData15307 cData15044 cProof239 = true :=
  by decide +kernel
end Concise.NativeJointCompositionalCertificate
