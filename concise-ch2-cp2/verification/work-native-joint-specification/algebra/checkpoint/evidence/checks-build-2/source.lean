import NativeJointScalarReflectionCore

/-! Executable checks distinguish supplied scalar hypotheses, exact atoms and
binder scopes from unchecked assumptions. No semantic truth is given to codes. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace Concise.NativeJointScalarReflectionChecks
open NativeJointSyntax NativeJointElaboration NativeJointScalarReflectionCore

def commute (t : Term) : RuleCode where
  atoms := [t]
  equationIndices := []
  guardIndices := []
  proof := .ideal (.add (.var 0) .one) (.add .one (.var 0)) []
  left := .add t .one
  right := .add .one t

def cancel : RuleCode where
  atoms := [.bound 0]
  equationIndices := []
  guardIndices := [0]
  proof := .ideal (.mul (.var 0) (.inv (.var 0))) .one []
  left := .mul (.bound 0) (.inv (.bound 0))
  right := .one

def nonzero : TypedFormula [.scalar] :=
  .imp (.eq (.bound .zero) .zero) .falsity

def inverseCongruence : RuleCode where
  atoms := [.bound 0, .bound 1]
  equationIndices := [0]
  guardIndices := []
  proof := .inv (.premise 0)
  left := .inv (.bound 0)
  right := .inv (.bound 1)

theorem polynomial_accepted :
    (inferRule [.scalar] [] (commute (.bound 0))).isSome = true := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem function_application_atom_accepted :
    (inferRule [.arrow .scalar .scalar, .scalar] []
      (commute (.app (.bound 0) (.bound 1)))).isSome = true := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem finite_sum_atom_accepted :
    (inferRule [.list .scalar] []
      (commute (.sum (.bound 0) (.bound 0)))).isSome = true := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem missing_atom_rejected :
    (inferRule [.scalar] [] { commute (.bound 0) with atoms := [] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem different_atom_rejected :
    (inferRule [.scalar, .scalar] []
      { commute (.bound 0) with atoms := [.bound 1] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem escaping_atom_rejected :
    (inferRule [.scalar] [] { commute (.bound 0) with atoms := [.bound 1] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem nonscalar_atom_rejected :
    (inferRule [.scalar] [] { commute (.bound 0) with atoms := [.boolean true] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem guarded_cancellation_accepted :
    (inferRule [.scalar] [nonzero] cancel).isSome = true := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem unsupplied_guard_rejected :
    (inferRule [.scalar] [nonzero] { cancel with guardIndices := [] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem missing_guard_index_rejected :
    (inferRule [.scalar] [] cancel).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem out_of_range_guard_rejected :
    (inferRule [.scalar] [nonzero] { cancel with guardIndices := [1] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem wrong_guard_formula_rejected :
    (inferRule [.scalar] [.truth] cancel).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem different_guard_term_rejected :
    (inferRule [.scalar, .scalar]
      [.imp (.eq (.bound (.succ .zero)) .zero) .falsity]
      { cancel with atoms := [.bound 0, .bound 1] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem nonscalar_guard_rejected :
    (inferRule [.scalar] [.imp (.eq (.boolean true) (.boolean false)) .falsity]
      cancel).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem inverse_congruence_without_guard_accepted :
    (inferRule [.scalar, .scalar] [.eq (.bound .zero) (.bound (.succ .zero))]
      inverseCongruence).isSome = true := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem missing_equation_rejected :
    (inferRule [.scalar, .scalar] [] inverseCongruence).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem unsupplied_equation_rejected :
    (inferRule [.scalar, .scalar] [.eq (.bound .zero) (.bound (.succ .zero))]
      { inverseCongruence with equationIndices := [] }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem nonscalar_equation_rejected :
    (inferRule [.scalar, .scalar] [.eq (.boolean true) (.boolean false)]
      inverseCongruence).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

theorem altered_conclusion_rejected :
    (inferRule [.scalar] [] { commute (.bound 0) with right := .zero }).isSome = false := by
  simp [inferRule, commute, cancel, inverseCongruence, scalar, atomTerms,
    elaborate, expect, inferTyped, reify, atomIndex, selected, formulaAt,
    equation, guardTerm, nonzero]
  decide

end Concise.NativeJointScalarReflectionChecks
