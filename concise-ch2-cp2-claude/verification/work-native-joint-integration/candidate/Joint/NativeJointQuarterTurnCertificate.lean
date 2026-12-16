import NativeJointCombinedCore
import NativeJointCompanionCertificate

/-! Raw proofs for the existing companion map as an additive point operation.
For unit phase its square is pointwise negation, with no norm restriction on
the point. A square root of negation on the point carrier is not a scalar root
of -1. Only generic algebra/normalization rules and ordinary logical rules are
used; no quarter-turn, companion-acceptance or source theorem is an inference. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointQuarterTurnCertificate
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
abbrev P := Proof NativeJointCombinedCore.RuleCode
abbrev A := NativeGeometryCore.Term
abbrev pointTy := NativeJointCompanionCertificate.pairTy
abbrev quarterTurn := NativeJointCompanionCertificate.witness

def pointNeg (u : Term) : Term := .pair (.neg (.fst u)) (.neg (.snd u))
def pointAdd (u v : Term) : Term :=
  .pair (.add (.fst u) (.fst v)) (.add (.snd u) (.snd v))
def unitPhase (delta : Term) : Formula := .eq (.mul delta (.star delta)) .one
def squareEquation (u delta : Term) : Formula :=
  .eq (quarterTurn (quarterTurn u delta) delta) (pointNeg u)
def addEquation (u v delta : Term) : Formula :=
  .eq (quarterTurn (pointAdd u v) delta)
    (pointAdd (quarterTurn u delta) (quarterTurn v delta))

def sentence : Formula := all 0 .scalar (all 1 pointTy
  (.imp (unitPhase (.free 0)) (squareEquation (.free 1) (.free 0))))
def addSentence : Formula := all 0 .scalar (all 1 pointTy (all 2 pointTy
  (addEquation (.free 1) (.free 2) (.free 0))))

/-- Restore the literal coordinate goal only after its normalized equation
has passed the existing scalar ideal checker with the selected hypotheses. -/
def reflectNormalized (Γ : List Ty) (goal : Formula) (atoms : List Term)
    (indices : List Nat) (left right : A) (coefficients : List A) : P :=
  match NativeJointNormalizationInference.normalizedFormula Γ 2 32 goal with
  | some (.eq s t) =>
    .impElim (.eq s t)
      (.rule (.inr (.inl (.restoreFormula 2 32 goal))))
      (.rule (.inl ⟨atoms, indices, [], .ideal left right coefficients, s, t⟩))
  | _ => .truth

/-- Context [u,delta], with precisely the phase equation as hypothesis 0. -/
def squareCoordinate (first : Bool) : P :=
  let u := Term.bound 0
  let delta := Term.bound 1
  let twice := quarterTurn (quarterTurn u delta) delta
  let negative := pointNeg u
  let goal := if first then Formula.eq (.fst twice) (.fst negative)
    else Formula.eq (.snd twice) (.snd negative)
  let x : A := if first then .var 0 else .var 1
  let d : A := .var 2
  let left : A := if first then .neg (.mul d (.conj (.mul d (.conj x))))
    else .mul d (.conj (.neg (.mul d (.conj x))))
  reflectNormalized [pointTy, .scalar] goal [.fst u, .snd u, delta]
    [0] left (.neg x) [.neg x]

def certificate : P :=
  .allIntro (.allIntro (.impIntro (.prodExt (squareCoordinate true) (squareCoordinate false))))

/-- Context [v,u,delta]; additivity has no phase or point hypothesis. -/
def addCoordinate (first : Bool) : P :=
  let v := Term.bound 0
  let u := Term.bound 1
  let delta := Term.bound 2
  let moved := quarterTurn (pointAdd u v) delta
  let summed := pointAdd (quarterTurn u delta) (quarterTurn v delta)
  let goal := if first then Formula.eq (.fst moved) (.fst summed)
    else Formula.eq (.snd moved) (.snd summed)
  let x : A := if first then .var 1 else .var 0
  let y : A := if first then .var 3 else .var 2
  let d : A := .var 4
  let left : A := if first then .neg (.mul d (.conj (.add x y)))
    else .mul d (.conj (.add x y))
  let right : A := if first then .add (.neg (.mul d (.conj x))) (.neg (.mul d (.conj y)))
    else .add (.mul d (.conj x)) (.mul d (.conj y))
  reflectNormalized [pointTy, pointTy, .scalar] goal
    [.fst u, .snd u, .fst v, .snd v, delta] [] left right []

def addCertificate : P :=
  .allIntro (.allIntro (.allIntro (.prodExt (addCoordinate true) (addCoordinate false))))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem add_sentence_well_formed : wellFormed [] addSentence = true := by decide
theorem accepted : NativeJointCombinedCore.check certificate sentence = true := by decide
theorem add_accepted : NativeJointCombinedCore.check addCertificate addSentence = true := by decide

end Concise.NativeJointQuarterTurnCertificate
