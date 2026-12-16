import NativeJointNormalizationInference

/-! Kernel-evaluated checks for normalization under binders, newly created
redexes, finite-list folds, and rejection of false or ill-typed conclusions. -/
namespace Concise.NativeJointNormalizationChecks
open NativeJointSyntax NativeJointNormalizationInference NativeJointExtensible

def nested : Term := .app (.lam .scalar (.lam .scalar (.bound 1))) .zero

theorem nested_no_capture : normalizedTerm [] 2 8 nested = some (.lam .scalar .zero) := by decide

theorem accepts_nested_reduction : check inferRule (.rule (.termEq 2 8 nested))
    (.eq nested (.lam .scalar .zero)) = true := by decide

theorem rejects_captured_result : check inferRule (.rule (.termEq 2 8 nested))
    (.eq nested (.lam .scalar (.bound 0))) = false := by decide

theorem zero_passes_preserve_syntax : normalizedTerm [] 0 100 nested = some nested := by decide

theorem rejects_insufficient_work : check inferRule (.rule (.termEq 0 100 nested))
    (.eq nested (.lam .scalar .zero)) = false := by decide

def createdRedex : Term :=
  .app (.lam (.arrow .scalar .scalar) (.app (.bound 0) .one)) (.lam .scalar (.bound 0))

theorem reduces_created_redex : normalizedTerm [] 2 8 createdRedex = some .one := by decide

theorem no_assumed_scalar_law : normalizedTerm [] 3 8 (.add .zero .one) =
    some (.add .zero .one) := by decide

theorem rejects_unjustified_scalar_law : check inferRule (.rule (.termEq 3 8 (.add .zero .one)))
    (.eq (.add .zero .one) .one) = false := by decide

theorem literal_fold_preserved : normalizedTerm [] 3 12
    (.sum (.cons .one (.cons .zero (.nil .scalar))) (.mul (.bound 0) .one)) =
    some (.add (.mul .one .one) (.add (.mul .zero .one) .zero)) := by decide

theorem accepts_under_quantifier : check inferRule
    (.allIntro (.rule (.termEq 2 8 (.fst (.pair (.bound 0) .zero)))) )
    (.all .scalar (.eq (.fst (.pair (.bound 0) .zero)) (.bound 0))) = true := by decide

theorem restores_original_formula : check inferRule
    (.impElim (.eq (.lam .scalar .zero) (.lam .scalar .zero))
      (.rule (.restoreFormula 2 8 (.eq nested (.lam .scalar .zero)))) .eqRefl)
    (.eq nested (.lam .scalar .zero)) = true := by decide

theorem rejects_unbound_payload : check inferRule
    (.rule (.restoreFormula 2 8 (.eq (.bound 0) .zero))) .truth = false := by decide

end Concise.NativeJointNormalizationChecks
