import NativeJointOperatorCertificate
import NativeJointScalarReflectionCore

/-! Exact current-calculus diagnostic for the proposed halving witness. The
closed target and witness are well typed, and their scalar halving identity
passes rational normalization only with the literal-two nonzero guard.
No closed halving acceptance or new inference rule is asserted here. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointHalvingGuardDiagnostic
open NativeJointSyntax NativeJointElaboration
open NativeJointQuarterTurnCertificate (pointTy pointAdd)
open NativeJointOperatorCertificate (operatorTy additive)
abbrev A := NativeGeometryCore.Term

def two : A := .add .one .one
def half : A := .inv two
def doubledHalf : A := .add (.mul half (.var 0)) (.mul half (.var 0))

def twoTerm : Term := .add .one .one
def halfTerm : Term := .inv twoTerm
def witness : Term := .lam pointTy
  (.pair (.mul halfTerm (.fst (.bound 0))) (.mul halfTerm (.snd (.bound 0))))
def halves (h x : Term) : Formula := .eq (pointAdd (.app h x) (.app h x)) x
def commutes (h x : Term) : Formula :=
  .eq (.app h (.app NativeJointOperatorCertificate.witness x))
    (.app NativeJointOperatorCertificate.witness (.app h x))
def sentence : Formula := exist 0 operatorTy
  (.conj (all 1 pointTy (all 2 pointTy (additive (.free 0) (.free 1) (.free 2))))
    (.conj (all 1 pointTy (halves (.free 0) (.free 1)))
      (all 1 pointTy (commutes (.free 0) (.free 1)))))

theorem target_well_formed : wellFormed [] sentence = true := by decide
theorem witness_well_typed : infer [] witness = some operatorTy := by decide

theorem inverse_two_guard : (NativeGeometryCore.normalize half).guards = [two] := rfl

theorem empty_context_has_no_guard (t : A) : NativeGeometryCore.member t [] = false := rfl

theorem literal_two_nonzero_not_recognized :
    NativeGeometryCore.checkFormula [] (.nonzero two) = false := by decide

/-- Polynomial cross multiplication succeeds; the denominator guard is the obstruction. -/
theorem cross_multiplication_succeeds :
    let p := NativeGeometryCore.normalize doubledHalf
    let q := NativeGeometryCore.normalize (.var 0)
    NativeGeometryCore.polyMul p.num q.den = NativeGeometryCore.polyMul q.num p.den := by decide

theorem halving_without_guard_rejected :
    NativeGeometryCore.checkEq [] doubledHalf (.var 0) = false := by decide

theorem halving_with_guard_accepted :
    NativeGeometryCore.checkEq [two] doubledHalf (.var 0) = true := by decide

theorem equality_certificate_without_guard_rejected :
    NativeEqualityCore.check [] [] (.ideal doubledHalf (.var 0) []) doubledHalf (.var 0) = false := by decide

theorem equality_certificate_with_guard_accepted :
    NativeEqualityCore.check [two] [] (.ideal doubledHalf (.var 0) []) doubledHalf (.var 0) = true := by decide

def scalarRule : NativeJointScalarReflectionCore.RuleCode where
  atoms := [.bound 0]
  equationIndices := []
  guardIndices := []
  proof := .ideal doubledHalf (.var 0) []
  left := .add (.mul halfTerm (.bound 0)) (.mul halfTerm (.bound 0))
  right := .bound 0

def nonzeroTwo : TypedFormula [.scalar] :=
  .imp (.eq (.add .one .one) .zero) .falsity

theorem typed_rule_without_guard_rejected :
    (NativeJointScalarReflectionCore.inferRule [.scalar] [] scalarRule).isSome = false := by decide

theorem typed_rule_with_guard_accepted :
    (NativeJointScalarReflectionCore.inferRule [.scalar] [nonzeroTwo]
      { scalarRule with guardIndices := [0] }).isSome = true := by decide

theorem unselected_guard_is_insufficient :
    (NativeJointScalarReflectionCore.inferRule [.scalar] [nonzeroTwo] scalarRule).isSome = false := by decide

end Concise.NativeJointHalvingGuardDiagnostic
