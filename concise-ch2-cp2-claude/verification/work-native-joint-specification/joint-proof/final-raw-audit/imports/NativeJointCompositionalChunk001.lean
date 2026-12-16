import NativeJointCompositionalChunk000

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData1304 : TypedFormula cData901 :=
  (.eq cData1135 cData1301)

def cData1305 : TypedFormula cData901 :=
  (.eq cData1301 cData1135)

def cProof16 : P :=
  .fstPair

theorem cAccepted16 : checkTyped inferRule cData901 cData1300 cData1305 cProof16 = true :=
  by decide +kernel

def cProof17 : P :=
  (.eqSymm cProof16)

theorem cAccepted17 : checkTyped inferRule cData901 cData1300 cData1304 cProof17 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData901 cData1300 cData1135 cData1301 cProof16 cAccepted16)

def cData1306 : Σ a, TypedTerm cData901 a :=
  ⟨.scalar, cData1135⟩

def cData1307 : Term :=
  (.neg (.mul (.bound 1) (.star (.snd (.bound 2)))))

def cProof18 : P :=
  (.eqTrans cData1307 cProof15 cProof17)

theorem cAccepted18 : checkTyped inferRule cData901 cData1300 cData1302 cProof18 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData901 cData1300 .scalar cData906 cData1301 cData1135 cData1307 cData1306 cProof15 cProof17 (by rfl) (by rfl) cAccepted15 cAccepted17)

def cData1308 : TypedTerm cData901 cData4 :=
  (.snd cData1137)

def cData1309 : TypedFormula cData901 :=
  (.eq cData910 cData1308)

def cData1310 : TypedFormula cData901 :=
  (.eq cData910 cData1136)

def cProof19 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.fst (.bound 2)), (.snd (.bound 2)), (.bound 1), (.fst (.bound 0)), (.snd (.bound 0))] [3, 1, 0] [] (.ideal (.var 4) (.mul (.var 2) (.conj (.var 0))) [(.neg (.var 4)), (.var 1), (.conj (.var 0))]) (.snd (.bound 0)) (.mul (.bound 1) (.star (.fst (.bound 2))))))))

theorem cAccepted19 : checkTyped inferRule cData901 cData1300 cData1310 cProof19 = true :=
  by decide +kernel

def cData1311 : TypedFormula cData901 :=
  (.eq cData1136 cData1308)

def cData1312 : TypedFormula cData901 :=
  (.eq cData1308 cData1136)

def cProof20 : P :=
  .sndPair

theorem cAccepted20 : checkTyped inferRule cData901 cData1300 cData1312 cProof20 = true :=
  by decide +kernel

def cProof21 : P :=
  (.eqSymm cProof20)

theorem cAccepted21 : checkTyped inferRule cData901 cData1300 cData1311 cProof21 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData901 cData1300 cData1136 cData1308 cProof20 cAccepted20)

def cData1313 : Σ a, TypedTerm cData901 a :=
  ⟨.scalar, cData1136⟩

def cData1314 : Term :=
  (.mul (.bound 1) (.star (.fst (.bound 2))))

def cProof22 : P :=
  (.eqTrans cData1314 cProof19 cProof21)

theorem cAccepted22 : checkTyped inferRule cData901 cData1300 cData1309 cProof22 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData901 cData1300 .scalar cData910 cData1308 cData1136 cData1314 cData1313 cProof19 cProof21 (by rfl) (by rfl) cAccepted19 cAccepted21)

def cProof23 : P :=
  (.prodExt cProof18 cProof22)

theorem cAccepted23 : checkTyped inferRule cData901 cData1300 cData1138 cProof23 = true :=
  (NativeJointStructuralComposition.prodExt inferRule cData901 cData1300 cData905 cData1137 cProof18 cProof22 cAccepted18 cAccepted22)

def cProof24 : P :=
  (.impIntro cProof23)

theorem cAccepted24 : checkTyped inferRule cData901 cData1298 cData1299 cProof24 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData901 cData1298 cData920 cData1138 cProof23 cAccepted23)

def cProof25 : P :=
  (.hyp 1)

theorem cAccepted25 : checkTyped inferRule cData901 cData1298 cData921 cProof25 = true :=
  by decide +kernel

def cData1315 : Formula :=
  (.eq (.add (.mul (.star (.fst (.bound 2))) (.fst (.bound 0))) (.mul (.star (.snd (.bound 2))) (.snd (.bound 0)))) .zero)

def cProof26 : P :=
  (.conjRight cData1315 cProof25)

theorem cAccepted26 : checkTyped inferRule cData901 cData1298 cData920 cProof26 = true :=
  (NativeJointStructuralComposition.conjRight inferRule cData901 cData1298 cData920 cData914 cData1315 cProof25 (by rfl) cAccepted25)

def cData1316 : Formula :=
  (.eq (.add (.mul (.fst (.bound 2)) (.snd (.bound 0))) (.neg (.mul (.snd (.bound 2)) (.fst (.bound 0))))) (.bound 1))

def cProof27 : P :=
  (.impElim cData1316 cProof24 cProof26)

theorem cAccepted27 : checkTyped inferRule cData901 cData1298 cData1138 cProof27 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData901 cData1298 cData1138 cData920 cData1316 cProof24 cProof26 (by rfl) cAccepted24 cAccepted26)

def cProof28 : P :=
  (.impIntro cProof27)

theorem cAccepted28 : checkTyped inferRule cData901 cData1296 cData1297 cProof28 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData901 cData1296 cData914 cData1138 cProof27 cAccepted27)

def cProof29 : P :=
  (.hyp 0)

theorem cAccepted29 : checkTyped inferRule cData901 cData1296 cData921 cProof29 = true :=
  by decide +kernel

def cProof30 : P :=
  (.conjLeft cData1316 cProof29)

theorem cAccepted30 : checkTyped inferRule cData901 cData1296 cData914 cProof30 = true :=
  (NativeJointStructuralComposition.conjLeft inferRule cData901 cData1296 cData914 cData920 cData1316 cProof29 (by rfl) cAccepted29)

def cProof31 : P :=
  (.impElim cData1315 cProof28 cProof30)

theorem cAccepted31 : checkTyped inferRule cData901 cData1296 cData1138 cProof31 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData901 cData1296 cData1138 cData914 cData1315 cProof28 cProof30 (by rfl) cAccepted28 cAccepted30)
end Concise.NativeJointCompositionalCertificate
