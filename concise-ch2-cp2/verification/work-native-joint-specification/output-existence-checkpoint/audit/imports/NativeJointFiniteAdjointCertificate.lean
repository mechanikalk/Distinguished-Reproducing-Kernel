import NativeJointAdjointCertificate
import NativeJointCertificateBuilders
import NativeJointFiniteInference

/-! A complete finite-row adjoint certificate. The left side is the literal
sum over the mapped row list, not a pointwise proxy. Arbitrary coefficients,
rows, matrices and both kernel faces are universally quantified. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointFiniteAdjointCertificate
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
open NativeJointAdjointCertificate (pointTy kernel overlap applyMatrix applyAdjoint)
open NativeJointCertificateBuilders

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
abbrev P := Proof RuleCode
def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule
def rowTy : Ty := .prod .scalar pointTy
def mappedRow (a b c d row : Term) : Term :=
  .pair (.fst row) (applyMatrix a b c d (.snd row))
def weighted (face z row : Term) : Term :=
  .mul (.fst row) (kernel face (overlap z (.snd row)))
def equation (face a b c d z rows : Term) : Formula :=
  .eq (.sum (.map rows (abstractTerm 99 0 (mappedRow a b c d (.free 99))))
        (abstractTerm 99 0 (weighted face z (.free 99))))
    (.sum rows (abstractTerm 99 0 (weighted face (applyAdjoint a b c d z) (.free 99))))
def sentence : Formula :=
  all 0 .boolean (all 1 .scalar (all 2 .scalar (all 3 .scalar (all 4 .scalar
    (all 5 pointTy (all 6 (.list rowTy)
      (equation (.free 0) (.free 1) (.free 2) (.free 3) (.free 4) (.free 5) (.free 6))))))))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide

def outerContext : List Ty := [.list rowTy,pointTy,.scalar,.scalar,.scalar,.scalar,.boolean]
def rowContext : List Ty := rowTy :: outerContext
def rowMap : Term := mappedRow (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 0)
def leftBody : Term := weighted (.bound 7) (.bound 2) (.bound 0)
def rightBody : Term := weighted (.bound 7)
  (applyAdjoint (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)) (.bound 0)
def fusion : Formula :=
  ((NativeJointFiniteInference.inferRule outerContext []
    (.sumMap rowTy (.bound 0) rowMap leftBody)).map eraseFormula).getD .falsity

/-- Introduce multiplication by the actual row coefficient with ordinary
logical equality substitution; the kernel equality is the instantiated closed
adjoint proof, rechecked inside this row binder. -/
def weightedPointwise : Option (Formula × P) := do
  let (goal, proof) ← specialize rowContext NativeJointAdjointCertificate.sentence
    [.bound 7,.bound 6,.bound 5,.bound 4,.bound 3,.bound 2,.snd (.bound 0)]
    (mapRule Sum.inl NativeJointAdjointCertificate.certificate)
  let .eq left right := goal | none
  let coefficient := Term.fst (.bound 0)
  let result := Formula.eq (.mul coefficient left) (.mul coefficient right)
  let template := abstractFormula 999 0
    (.eq (.mul coefficient left) (.mul coefficient (.free 999)))
  return (result, .eqSubst .scalar template left right proof .eqRefl)

def rowProof (fusedBody : Term) : P :=
  match weightedPointwise with
  | some (original, proof) =>
      let normalized := (NativeJointNormalizationInference.normalizedFormula rowContext 2 32 original).getD .falsity
      let desired := Formula.eq fusedBody rightBody
      .impElim normalized
        (.rule (.inl (.inr (.inl (.restoreFormula 2 32 desired)))))
        (.impElim original
          (.rule (.inl (.inr (.inl (.normalizeFormula 2 32 original))))) proof)
  | none => .truth

def finiteStep : P :=
  match fusion with
  | .eq _ (.sum _ fusedBody) =>
      let middle := Term.sum (.bound 0) fusedBody
      .eqTrans middle
        (.rule (.inr (.sumMap rowTy (.bound 0) rowMap leftBody)))
        (.impElim (.all rowTy (.eq fusedBody rightBody))
          (.rule (.inr (.sumCongruence rowTy (.bound 0) fusedBody rightBody)))
          (.allIntro (rowProof fusedBody)))
  | _ => .truth

def certificate : P :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro finiteStep))))))

theorem accepted : check inferRule certificate sentence = true := by decide

end Concise.NativeJointFiniteAdjointCertificate
