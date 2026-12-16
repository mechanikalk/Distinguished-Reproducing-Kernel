import NativeJointStructuralScalarCorrect
import NativeJointScalarReflectionChecks

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointStructuralScalarChecks
open NativeJointSyntax NativeJointElaboration NativeJointScalarReflectionCore NativeJointScalarReflectionChecks

theorem polynomial_accepted :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [] (commute (.bound 0))).isSome = true := by decide

theorem function_application_atom_accepted :
    (NativeJointStructuralScalarCore.inferRule [.arrow .scalar .scalar, .scalar] []
      (commute (.app (.bound 0) (.bound 1)))).isSome = true := by decide

theorem finite_sum_atom_accepted :
    (NativeJointStructuralScalarCore.inferRule [.list .scalar] []
      (commute (.sum (.bound 0) (.bound 0)))).isSome = true := by decide

theorem missing_atom_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [] { commute (.bound 0) with atoms := [] }).isSome = false := by decide

theorem different_atom_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar, .scalar] []
      { commute (.bound 0) with atoms := [.bound 1] }).isSome = false := by decide

theorem escaping_atom_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [] { commute (.bound 0) with atoms := [.bound 1] }).isSome = false := by decide

theorem nonscalar_atom_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [] { commute (.bound 0) with atoms := [.boolean true] }).isSome = false := by decide

theorem guarded_cancellation_accepted :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [nonzero] cancel).isSome = true := by decide

theorem unsupplied_guard_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [nonzero] { cancel with guardIndices := [] }).isSome = false := by decide

theorem missing_guard_index_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [] cancel).isSome = false := by decide

theorem out_of_range_guard_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [nonzero] { cancel with guardIndices := [1] }).isSome = false := by decide

theorem wrong_guard_formula_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [.truth] cancel).isSome = false := by decide

theorem different_guard_term_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar, .scalar]
      [.imp (.eq (.bound (.succ .zero)) .zero) .falsity]
      { cancel with atoms := [.bound 0, .bound 1] }).isSome = false := by decide

theorem nonscalar_guard_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [.imp (.eq (.boolean true) (.boolean false)) .falsity]
      cancel).isSome = false := by decide

theorem inverse_congruence_without_guard_accepted :
    (NativeJointStructuralScalarCore.inferRule [.scalar, .scalar] [.eq (.bound .zero) (.bound (.succ .zero))]
      inverseCongruence).isSome = true := by decide

theorem missing_equation_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar, .scalar] [] inverseCongruence).isSome = false := by decide

theorem unsupplied_equation_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar, .scalar] [.eq (.bound .zero) (.bound (.succ .zero))]
      { inverseCongruence with equationIndices := [] }).isSome = false := by decide

theorem nonscalar_equation_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar, .scalar] [.eq (.boolean true) (.boolean false)]
      inverseCongruence).isSome = false := by decide

theorem altered_conclusion_rejected :
    (NativeJointStructuralScalarCore.inferRule [.scalar] [] { commute (.bound 0) with right := .zero }).isSome = false := by decide

theorem duplicate_atom_uses_first_index :
    NativeJointStructuralScalarCore.atomIndex (Γ := [.scalar, .scalar])
      (.bound .zero) [.bound .zero, .bound (.succ .zero), .bound .zero] = some 0 := by decide

theorem later_atom_uses_its_index :
    NativeJointStructuralScalarCore.atomIndex (Γ := [.scalar, .scalar])
      (.bound (.succ .zero)) [.bound .zero, .bound (.succ .zero), .bound .zero] = some 1 := by decide

theorem absent_atom_rejected :
    NativeJointStructuralScalarCore.atomIndex (Γ := [.scalar, .scalar])
      (.bound (.succ .zero)) [.bound .zero, .bound .zero] = none := by decide

end Concise.NativeJointStructuralScalarChecks
