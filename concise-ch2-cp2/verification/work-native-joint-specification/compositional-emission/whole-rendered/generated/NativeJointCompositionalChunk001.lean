import NativeJointCompositionalChunk000

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData77 : TypedFormula cData61 :=
  (.eq (a := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.fst (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))))

def cData78 : TypedFormula cData61 :=
  (.eq (a := .scalar) (.fst (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))))

def cProof16 : P :=
  .fstPair

theorem cAccepted16 : checkTyped inferRule cData61 cData74 cData78 cProof16 = true :=
  by decide +kernel

def cData79 : TypedTerm cData61 .scalar :=
  (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))

def cData80 : TypedTerm cData61 .scalar :=
  (.fst (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))))

def cProof17 : P :=
  (.eqSymm cProof16)

theorem cAccepted17 : checkTyped inferRule cData61 cData74 cData77 cProof17 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData61 cData74 cData79 cData80 cProof16 cAccepted16)

def cData81 : TypedTerm cData61 .scalar :=
  (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) .zero))

def cData82 : Σ a, TypedTerm cData61 a :=
  ⟨.scalar, cData79⟩

def cData83 : Term :=
  (.neg (.mul (.bound 1) (.star (.snd (.bound 2)))))

def cProof18 : P :=
  (.eqTrans cData83 cProof15 cProof17)

theorem cAccepted18 : checkTyped inferRule cData61 cData74 cData75 cProof18 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData61 cData74 .scalar cData81 cData80 cData79 cData83 cData82 cProof15 cProof17 (by rfl) (by rfl) cAccepted15 cAccepted17)

def cData84 : TypedFormula cData61 :=
  (.eq (a := .scalar) (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) .zero)) (.snd (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))))

def cData85 : TypedFormula cData61 :=
  (.eq (a := .scalar) (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) .zero)) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))

def cProof19 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.fst (.bound 2)), (.snd (.bound 2)), (.bound 1), (.fst (.bound 0)), (.snd (.bound 0))] [3, 1, 0] [] (.ideal (.var 4) (.mul (.var 2) (.conj (.var 0))) [(.neg (.var 4)), (.var 1), (.conj (.var 0))]) (.snd (.bound 0)) (.mul (.bound 1) (.star (.fst (.bound 2))))))))

theorem cAccepted19 : checkTyped inferRule cData61 cData74 cData85 cProof19 = true :=
  by decide +kernel

def cData86 : TypedFormula cData61 :=
  (.eq (a := .scalar) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))) (.snd (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))))

def cData87 : TypedFormula cData61 :=
  (.eq (a := .scalar) (.snd (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))

def cProof20 : P :=
  .sndPair

theorem cAccepted20 : checkTyped inferRule cData61 cData74 cData87 cProof20 = true :=
  by decide +kernel

def cData88 : TypedTerm cData61 .scalar :=
  (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))

def cData89 : TypedTerm cData61 .scalar :=
  (.snd (a := .scalar) (b := .scalar) (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))))

def cProof21 : P :=
  (.eqSymm cProof20)

theorem cAccepted21 : checkTyped inferRule cData61 cData74 cData86 cProof21 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData61 cData74 cData88 cData89 cProof20 cAccepted20)

def cData90 : TypedTerm cData61 .scalar :=
  (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) .zero))

def cData91 : Σ a, TypedTerm cData61 a :=
  ⟨.scalar, cData88⟩

def cData92 : Term :=
  (.mul (.bound 1) (.star (.fst (.bound 2))))

def cProof22 : P :=
  (.eqTrans cData92 cProof19 cProof21)

theorem cAccepted22 : checkTyped inferRule cData61 cData74 cData84 cProof22 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData61 cData74 .scalar cData90 cData89 cData88 cData92 cData91 cProof19 cProof21 (by rfl) (by rfl) cAccepted19 cAccepted21)

def cData93 : TypedTerm cData61 (.prod .scalar .scalar) :=
  (.bound (a := (.prod .scalar .scalar)) .zero)

def cData94 : TypedTerm cData61 (.prod .scalar .scalar) :=
  (.pair (a := .scalar) (b := .scalar) (.neg (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.snd (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero))))))) (.mul (.bound (a := .scalar) (.succ .zero)) (.star (.fst (a := .scalar) (b := .scalar) (.bound (a := (.prod .scalar .scalar)) (.succ (.succ .zero)))))))

def cProof23 : P :=
  (.prodExt cProof18 cProof22)

theorem cAccepted23 : checkTyped inferRule cData61 cData74 cData68 cProof23 = true :=
  (NativeJointStructuralComposition.prodExt inferRule cData61 cData74 cData93 cData94 cProof18 cProof22 cAccepted18 cAccepted22)

def cProof24 : P :=
  (.impIntro cProof23)

theorem cAccepted24 : checkTyped inferRule cData61 cData71 cData72 cProof24 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData61 cData71 cData73 cData68 cProof23 cAccepted23)

def cProof25 : P :=
  (.hyp 1)

theorem cAccepted25 : checkTyped inferRule cData61 cData71 cData66 cProof25 = true :=
  by decide +kernel

def cData95 : Formula :=
  (.eq (.add (.mul (.star (.fst (.bound 2))) (.fst (.bound 0))) (.mul (.star (.snd (.bound 2))) (.snd (.bound 0)))) .zero)

def cProof26 : P :=
  (.conjRight cData95 cProof25)

theorem cAccepted26 : checkTyped inferRule cData61 cData71 cData73 cProof26 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData61 cData71 cData73 cData70 cData95 cProof25 (by rfl) cAccepted25)

def cData96 : Formula :=
  (.eq (.add (.mul (.fst (.bound 2)) (.snd (.bound 0))) (.neg (.mul (.snd (.bound 2)) (.fst (.bound 0))))) (.bound 1))

def cProof27 : P :=
  (.impElim cData96 cProof24 cProof26)

theorem cAccepted27 : checkTyped inferRule cData61 cData71 cData68 cProof27 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData61 cData71 cData68 cData73 cData96 cProof24 cProof26 (by rfl) cAccepted24 cAccepted26)

def cProof28 : P :=
  (.impIntro cProof27)

theorem cAccepted28 : checkTyped inferRule cData61 cData67 cData69 cProof28 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData61 cData67 cData70 cData68 cProof27 cAccepted27)

def cProof29 : P :=
  (.hyp 0)

theorem cAccepted29 : checkTyped inferRule cData61 cData67 cData66 cProof29 = true :=
  by decide +kernel

def cProof30 : P :=
  (.conjLeft cData96 cProof29)

theorem cAccepted30 : checkTyped inferRule cData61 cData67 cData70 cProof30 = true :=
  (NativeJointStructuralComposition.conjLeft inferRule cData61 cData67 cData70 cData73 cData96 cProof29 (by rfl) cAccepted29)

def cProof31 : P :=
  (.impElim cData95 cProof28 cProof30)

theorem cAccepted31 : checkTyped inferRule cData61 cData67 cData68 cProof31 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData61 cData67 cData68 cData70 cData95 cProof28 cProof30 (by rfl) cAccepted28 cAccepted30)
end Concise.NativeJointCompositionalCertificate
