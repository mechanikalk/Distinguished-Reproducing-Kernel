import NativeJointQuarterTurnCertificate

/-! A closed internal existence proposition for an additive square root of
point negation. The witness is the existing companion at unit phase one.
Its carrier is Point -> Point, not the original scalar sort. This adds no
inference rule and does not assert that all such operators form a field. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointOperatorCertificate
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
open NativeJointQuarterTurnCertificate (pointTy pointNeg pointAdd quarterTurn reflectNormalized)
abbrev P := Proof NativeJointCombinedCore.RuleCode
abbrev A := NativeGeometryCore.Term

def operatorTy : Ty := .arrow pointTy pointTy
def witness : Term := .lam pointTy (quarterTurn (.bound 0) .one)
def square (op x : Term) : Formula := .eq (.app op (.app op x)) (pointNeg x)
def additive (op x y : Term) : Formula :=
  .eq (.app op (pointAdd x y)) (pointAdd (.app op x) (.app op y))
def sentence : Formula := exist 0 operatorTy
  (.conj (all 1 pointTy (square (.free 0) (.free 1)))
    (all 1 pointTy (all 2 pointTy (additive (.free 0) (.free 1) (.free 2)))))

/-- The scalar ideal leaves have no premises: phase is literally one. -/
def squareCoordinate (first : Bool) : P :=
  let u := Term.bound 0
  let twice := Term.app witness (.app witness u)
  let negative := pointNeg u
  let goal := if first then Formula.eq (.fst twice) (.fst negative)
    else Formula.eq (.snd twice) (.snd negative)
  let x : A := if first then .var 0 else .var 1
  let left : A := if first then .neg (.mul .one (.conj (.mul .one (.conj x))))
    else .mul .one (.conj (.neg (.mul .one (.conj x))))
  reflectNormalized [pointTy] goal [.fst u, .snd u] [] left (.neg x) []

def addCoordinate (first : Bool) : P :=
  let v := Term.bound 0
  let u := Term.bound 1
  let moved := Term.app witness (pointAdd u v)
  let summed := pointAdd (.app witness u) (.app witness v)
  let goal := if first then Formula.eq (.fst moved) (.fst summed)
    else Formula.eq (.snd moved) (.snd summed)
  let x : A := if first then .var 1 else .var 0
  let y : A := if first then .var 3 else .var 2
  let left : A := if first then .neg (.mul .one (.conj (.add x y)))
    else .mul .one (.conj (.add x y))
  let right : A := if first then .add (.neg (.mul .one (.conj x))) (.neg (.mul .one (.conj y)))
    else .add (.mul .one (.conj x)) (.mul .one (.conj y))
  reflectNormalized [pointTy, pointTy] goal [.fst u, .snd u, .fst v, .snd v] [] left right []

def certificate : P := .exIntro witness
  (.conjIntro (.allIntro (.prodExt (squareCoordinate true) (squareCoordinate false)))
    (.allIntro (.allIntro (.prodExt (addCoordinate true) (addCoordinate false)))))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem witness_well_typed : infer [] witness = some operatorTy := by decide
theorem accepted : NativeJointCombinedCore.check certificate sentence = true := by decide

end Concise.NativeJointOperatorCertificate
