import NativeJointConditionalHalving

/-! Native nontriviality reduction using the unchanged checker. Existence of
a point different from (0,0) entails 1 != 0 and hence (1,1) != (0,0).
The resulting halving certificate retains anisotropy and nonzero-point
existence as explicit antecedents. It does not assert either antecedent. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointNontriviality
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
open NativeJointQuarterTurnCertificate (pointTy reflectNormalized)
open NativeJointConditionalHalving (zeroPoint diagonal anisotropy diagonalNonzero)
abbrev P := Proof NativeJointCombinedCore.RuleCode
abbrev A := NativeGeometryCore.Term

def oneEqualsZero : Formula := .eq .one .zero
def oneNonzero : Formula := .imp oneEqualsZero .falsity
def nonzeroPointBody : Formula := .imp (.eq (.bound 0) zeroPoint) .falsity
def nonzeroPoint : Formula := .ex pointTy nonzeroPointBody
def collapseBody : Formula := .eq (.bound 0) zeroPoint
def collapseSentence : Formula := .imp oneEqualsZero (.all pointTy collapseBody)

/-- Each coordinate x equals x*(1-0), using equation zero only. -/
def collapseCoordinate (first : Bool) : P :=
  let x := Term.bound 0
  let goal := if first then Formula.eq (.fst x) (.fst zeroPoint)
    else Formula.eq (.snd x) (.snd zeroPoint)
  let a : A := if first then .var 0 else .var 1
  reflectNormalized [pointTy] goal [.fst x, .snd x] [0] a .zero [a]

def collapseCertificate : P := .impIntro (.allIntro
  (.prodExt (collapseCoordinate true) (collapseCoordinate false)))

def unitSentence : Formula := .imp nonzeroPoint oneNonzero
def unitCertificate : P := .impIntro
  (.exElim pointTy nonzeroPointBody (.hyp 0) (.impIntro
    (.impElim (.eq (.bound 0) zeroPoint) (.hyp 1)
      (.allElim pointTy collapseBody (.bound 0)
        (.impElim oneEqualsZero collapseCertificate (.hyp 0))))))

def diagonalCollapseSentence : Formula := .imp (.eq diagonal zeroPoint) oneEqualsZero
def diagonalCollapseCertificate : P := .impIntro
  (.eqTrans (.fst diagonal) (.eqSymm .fstPair)
    (.eqTrans (.fst zeroPoint)
      (.eqSubst pointTy (.eq (.fst diagonal) (.fst (.bound 0)))
        diagonal zeroPoint (.hyp 0) .eqRefl)
      .fstPair))

def unitDiagonalSentence : Formula := .imp oneNonzero diagonalNonzero
def unitDiagonalCertificate : P := .impIntro (.impIntro
  (.impElim oneEqualsZero (.hyp 1)
    (.impElim (.eq diagonal zeroPoint) diagonalCollapseCertificate (.hyp 0))))

def diagonalSentence : Formula := .imp nonzeroPoint diagonalNonzero
def diagonalCertificate : P := .impIntro
  (.impElim oneNonzero unitDiagonalCertificate
    (.impElim nonzeroPoint unitCertificate (.hyp 0)))

def sentence : Formula :=
  .imp anisotropy (.imp nonzeroPoint NativeJointHalvingGuardDiagnostic.sentence)

/-- Composes proof data, not an imported acceptedness theorem or new rule. -/
def certificate : P := .impIntro (.impIntro
  (.impElim diagonalNonzero
    (.impElim anisotropy NativeJointConditionalHalving.geometricCertificate (.hyp 1))
    (.impElim nonzeroPoint diagonalCertificate (.hyp 0))))

theorem collapse_accepted : NativeJointCombinedCore.check collapseCertificate collapseSentence = true := by decide
theorem unit_accepted : NativeJointCombinedCore.check unitCertificate unitSentence = true := by decide
theorem diagonal_collapse_accepted :
    NativeJointCombinedCore.check diagonalCollapseCertificate diagonalCollapseSentence = true := by decide
theorem unit_diagonal_accepted :
    NativeJointCombinedCore.check unitDiagonalCertificate unitDiagonalSentence = true := by decide
theorem diagonal_accepted : NativeJointCombinedCore.check diagonalCertificate diagonalSentence = true := by decide
theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem accepted : NativeJointCombinedCore.check certificate sentence = true := by decide

#print axioms collapse_accepted
#print axioms unit_accepted
#print axioms diagonal_collapse_accepted
#print axioms unit_diagonal_accepted
#print axioms diagonal_accepted
#print axioms sentence_well_formed
#print axioms accepted
end Concise.NativeJointNontriviality
