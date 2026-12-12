import NativeJointOperatorCertificate

/-! A closed internal existence certificate for an additive quarter-turn and
an additive involutive reflection that anticommutes with it. Both witnesses
are point functions. The coordinate leaves use generic normalization and
scalar reflection with no premises; no target theorem is an inference rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointReflectionCertificate
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
open NativeJointQuarterTurnCertificate (pointTy pointNeg pointAdd reflectNormalized)
open NativeJointOperatorCertificate (operatorTy square additive)
abbrev P := Proof NativeJointCombinedCore.RuleCode
abbrev A := NativeGeometryCore.Term

def quarterTurnWitness : Term := NativeJointOperatorCertificate.witness
def reflectionWitness : Term :=
  .lam pointTy (.pair (.fst (.bound 0)) (.neg (.snd (.bound 0))))
def involutive (op x : Term) : Formula := .eq (.app op (.app op x)) x
def anticommute (j k x : Term) : Formula :=
  .eq (.app k (.app j x)) (pointNeg (.app j (.app k x)))
def sentence : Formula := exist 0 operatorTy (exist 1 operatorTy
  (.conj (all 2 pointTy (square (.free 0) (.free 2)))
    (.conj (all 2 pointTy (all 3 pointTy (additive (.free 0) (.free 2) (.free 3))))
      (.conj (all 2 pointTy (involutive (.free 1) (.free 2)))
        (.conj (all 2 pointTy (all 3 pointTy (additive (.free 1) (.free 2) (.free 3))))
          (all 2 pointTy (anticommute (.free 0) (.free 1) (.free 2))))))))

def involutiveCoordinate (first : Bool) : P :=
  let u := Term.bound 0
  let twice := Term.app reflectionWitness (.app reflectionWitness u)
  let goal := if first then Formula.eq (.fst twice) (.fst u)
    else Formula.eq (.snd twice) (.snd u)
  let x : A := if first then .var 0 else .var 1
  let left : A := if first then x else .neg (.neg x)
  reflectNormalized [pointTy] goal [.fst u, .snd u] [] left x []

def addCoordinate (first : Bool) : P :=
  let v := Term.bound 0
  let u := Term.bound 1
  let moved := Term.app reflectionWitness (pointAdd u v)
  let summed := pointAdd (.app reflectionWitness u) (.app reflectionWitness v)
  let goal := if first then Formula.eq (.fst moved) (.fst summed)
    else Formula.eq (.snd moved) (.snd summed)
  let x : A := if first then .var 0 else .var 1
  let y : A := if first then .var 2 else .var 3
  let left : A := if first then .add x y else .neg (.add x y)
  let right : A := if first then .add x y else .add (.neg x) (.neg y)
  reflectNormalized [pointTy, pointTy] goal [.fst u, .snd u, .fst v, .snd v] [] left right []

def anticommuteCoordinate (first : Bool) : P :=
  let u := Term.bound 0
  let leftTerm := Term.app reflectionWitness (.app quarterTurnWitness u)
  let rightTerm := pointNeg (.app quarterTurnWitness (.app reflectionWitness u))
  let goal := if first then Formula.eq (.fst leftTerm) (.fst rightTerm)
    else Formula.eq (.snd leftTerm) (.snd rightTerm)
  let x : A := if first then .var 1 else .var 0
  let left : A := .neg (.mul .one (.conj x))
  let right : A := if first then .neg (.neg (.mul .one (.conj (.neg x)))))
    else .neg (.mul .one (.conj x))
  reflectNormalized [pointTy] goal [.fst u, .snd u] [] left right []

def certificate : P := .exIntro quarterTurnWitness (.exIntro reflectionWitness
  (.conjIntro
    (.allIntro (.prodExt (NativeJointOperatorCertificate.squareCoordinate true)
      (NativeJointOperatorCertificate.squareCoordinate false)))
    (.conjIntro
      (.allIntro (.allIntro (.prodExt (NativeJointOperatorCertificate.addCoordinate true)
        (NativeJointOperatorCertificate.addCoordinate false))))
      (.conjIntro
        (.allIntro (.prodExt (involutiveCoordinate true) (involutiveCoordinate false)))
        (.conjIntro
          (.allIntro (.allIntro (.prodExt (addCoordinate true) (addCoordinate false))))
          (.allIntro (.prodExt (anticommuteCoordinate true) (anticommuteCoordinate false))))))))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem quarter_turn_well_typed : infer [] quarterTurnWitness = some operatorTy := by decide
theorem reflection_well_typed : infer [] reflectionWitness = some operatorTy := by decide
theorem accepted : NativeJointCombinedCore.check certificate sentence = true := by decide

end Concise.NativeJointReflectionCertificate
