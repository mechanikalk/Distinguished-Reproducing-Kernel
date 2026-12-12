import NativeJointHalvingGuardDiagnostic

/-! Existing native rules certify halving once its denominator is nonzero.
The second closed conditional derives that guard from explicit geometric
premises. Neither premise is asserted as an unconditional native member.
No inference rule, normalization procedure or original datum is changed. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointConditionalHalving
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
open NativeJointQuarterTurnCertificate (pointTy pointAdd)
open NativeJointHalvingGuardDiagnostic (two half twoTerm halfTerm witness halves commutes)
abbrev P := Proof NativeJointCombinedCore.RuleCode
abbrev A := NativeGeometryCore.Term

def nonzeroTwo : Formula := .imp (.eq twoTerm .zero) .falsity
def sentence : Formula := .imp nonzeroTwo NativeJointHalvingGuardDiagnostic.sentence

def reflectGuarded (Γ : List Ty) (goal : Formula) (atoms : List Term)
    (equations guards : List Nat) (left right : A) (coefficients : List A) : P :=
  match NativeJointNormalizationInference.normalizedFormula Γ 2 32 goal with
  | some (.eq s t) =>
    .impElim (.eq s t)
      (.rule (.inr (.inl (.restoreFormula 2 32 goal))))
      (.rule (.inl ⟨atoms, equations, guards, .ideal left right coefficients, s, t⟩))
  | _ => .truth

def addCoordinate (first : Bool) : P :=
  let v := Term.bound 0
  let u := Term.bound 1
  let moved := Term.app witness (pointAdd u v)
  let summed := pointAdd (.app witness u) (.app witness v)
  let goal := if first then Formula.eq (.fst moved) (.fst summed)
    else Formula.eq (.snd moved) (.snd summed)
  let x : A := if first then .var 0 else .var 1
  let y : A := if first then .var 2 else .var 3
  reflectGuarded [pointTy, pointTy] goal [.fst u, .snd u, .fst v, .snd v] [] [0]
    (.mul half (.add x y)) (.add (.mul half x) (.mul half y)) []

def doubleCoordinate (first : Bool) : P :=
  let u := Term.bound 0
  let doubled := pointAdd (.app witness u) (.app witness u)
  let goal := if first then Formula.eq (.fst doubled) (.fst u)
    else Formula.eq (.snd doubled) (.snd u)
  let x : A := if first then .var 0 else .var 1
  reflectGuarded [pointTy] goal [.fst u, .snd u] [] [0]
    (.add (.mul half x) (.mul half x)) x []

def commuteCoordinate (first : Bool) : P :=
  let u := Term.bound 0
  let left := Term.app witness (.app NativeJointOperatorCertificate.witness u)
  let right := Term.app NativeJointOperatorCertificate.witness (.app witness u)
  let goal := if first then Formula.eq (.fst left) (.fst right)
    else Formula.eq (.snd left) (.snd right)
  let x : A := if first then .var 1 else .var 0
  let lhs : A := if first then .mul half (.neg (.mul .one (.conj x)))
    else .mul half (.mul .one (.conj x))
  let rhs : A := if first then .neg (.mul .one (.conj (.mul half x)))
    else .mul .one (.conj (.mul half x))
  reflectGuarded [pointTy] goal [.fst u, .snd u] [] [0] lhs rhs []

def certificate : P := .impIntro (.exIntro witness
  (.conjIntro (.allIntro (.allIntro (.prodExt (addCoordinate true) (addCoordinate false))))
    (.conjIntro (.allIntro (.prodExt (doubleCoordinate true) (doubleCoordinate false)))
      (.allIntro (.prodExt (commuteCoordinate true) (commuteCoordinate false))))))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem accepted : NativeJointCombinedCore.check certificate sentence = true := by decide

def zeroPoint : Term := .pair .zero .zero
def diagonal : Term := .pair .one .one
def norm (x : Term) : Term :=
  .add (.mul (.star (.fst x)) (.fst x)) (.mul (.star (.snd x)) (.snd x))
def anisotropyBody : Formula := .imp (.eq (norm (.bound 0)) .zero) (.eq (.bound 0) zeroPoint)
def anisotropy : Formula := .all pointTy anisotropyBody
def diagonalNonzero : Formula := .imp (.eq diagonal zeroPoint) .falsity
def geometricGuardSentence : Formula := .imp anisotropy (.imp diagonalNonzero nonzeroTwo)

/-- Under [two=0, diagonal!=0, anisotropy], ordinary quantifier and implication
rules produce the contradiction. The polynomial leaf only uses equation 0. -/
def geometricGuardCertificate : P := .impIntro (.impIntro (.impIntro
  (.impElim (.eq diagonal zeroPoint) (.hyp 1)
    (.impElim (.eq (norm diagonal) .zero)
      (.allElim pointTy anisotropyBody diagonal (.hyp 2))
      (reflectGuarded [] (.eq (norm diagonal) .zero) [] [0] []
        (.add (.mul (.conj .one) .one) (.mul (.conj .one) .one)) .zero [.one])))))

def geometricSentence : Formula :=
  .imp anisotropy (.imp diagonalNonzero NativeJointHalvingGuardDiagnostic.sentence)

/-- Reuse the checked proof data under the two geometric hypotheses. -/
def geometricCertificate : P := .impIntro (.impIntro
  (.impElim nonzeroTwo certificate
    (.impElim diagonalNonzero
      (.impElim anisotropy geometricGuardCertificate (.hyp 1)) (.hyp 0))))

theorem geometric_guard_well_formed : wellFormed [] geometricGuardSentence = true := by decide
theorem geometric_guard_accepted :
    NativeJointCombinedCore.check geometricGuardCertificate geometricGuardSentence = true := by decide
theorem geometric_well_formed : wellFormed [] geometricSentence = true := by decide
theorem geometric_accepted :
    NativeJointCombinedCore.check geometricCertificate geometricSentence = true := by decide

end Concise.NativeJointConditionalHalving
