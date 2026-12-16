import NativeJointFiniteInference

/-! Kernel-evaluated acceptance/rejection tests for the exact universal premise,
type-changing maps, surrounding binders and nested capture avoidance. -/
namespace Concise.NativeJointFiniteChecks
open NativeJointSyntax NativeJointExtensible NativeJointFiniteInference

theorem accepts_sum_congruence_with_explicit_premise :
    check inferRule (.allIntro (.rule (.sumCongruence .scalar (.bound 0)
      (.add (.bound 0) .zero) (.bound 0))))
      (.all (.list .scalar) (.imp
        (.all .scalar (.eq (.add (.bound 0) .zero) (.bound 0)))
        (.eq (.sum (.bound 0) (.add (.bound 0) .zero)) (.sum (.bound 0) (.bound 0)))))
      = true := by decide

theorem rejects_sum_congruence_without_premise :
    check inferRule (.allIntro (.rule (.sumCongruence .scalar (.bound 0)
      (.add (.bound 0) .zero) (.bound 0))))
      (.all (.list .scalar)
        (.eq (.sum (.bound 0) (.add (.bound 0) .zero)) (.sum (.bound 0) (.bound 0))))
      = false := by decide

theorem accepts_empty_index_sum_congruence :
    check inferRule (.allIntro (.rule (.sumCongruence .index (.bound 0) .one .one)))
      (.all (.list .index) (.imp (.all .index (.eq .one .one))
        (.eq (.sum (.bound 0) .one) (.sum (.bound 0) .one)))) = true := by decide

theorem rejects_nonscalar_congruence_body :
    check inferRule (.allIntro (.rule (.sumCongruence .index (.bound 0) (.bound 0) .one)))
      (.all (.list .index) .truth) = false := by decide

theorem rejects_wrong_list_type :
    check inferRule (.rule (.sumCongruence .index (.nil .scalar) .one .one))
      .truth = false := by decide

theorem accepts_type_changing_sum_map :
    check inferRule (.allIntro (.allIntro (.rule (.sumMap .scalar (.bound 0)
      (.pair (.bound 0) (.bound 2)) (.add (.fst (.bound 0)) (.snd (.bound 0)))))))
      (.all .scalar (.all (.list .scalar)
        (.eq (.sum (.map (.bound 0) (.pair (.bound 0) (.bound 2)))
          (.add (.fst (.bound 0)) (.snd (.bound 0))))
        (.sum (.bound 0) (.add (.fst (.pair (.bound 0) (.bound 2)))
          (.snd (.pair (.bound 0) (.bound 2)))))))) = true := by decide

def nestedFormula (outside : Nat) : Formula :=
  .all .scalar (.all (.list .scalar)
    (.eq (.sum (.map (.bound 0) (.add (.bound 0) (.bound 2)))
      (.app (.lam .scalar (.add (.bound 1) (.bound 0))) .one))
      (.sum (.bound 0)
        (.app (.lam .scalar (.add (.add (.bound 1) (.bound outside)) (.bound 0))) .one))))

def nestedProof : Proof RuleCode :=
  .allIntro (.allIntro (.rule (.sumMap .scalar (.bound 0)
    (.add (.bound 0) (.bound 2)) (.app (.lam .scalar (.add (.bound 1) (.bound 0))) .one))))

theorem accepts_nested_capture_avoidance :
    check inferRule nestedProof (nestedFormula 3) = true := by decide

theorem rejects_nested_capture :
    check inferRule nestedProof (nestedFormula 1) = false := by decide

theorem rejects_out_of_scope_map_body :
    check inferRule (.rule (.sumMap .scalar (.nil .scalar) (.bound 1) .one))
      .truth = false := by decide

theorem rejects_out_of_scope_result_body :
    check inferRule (.rule (.sumMap .scalar (.nil .scalar) .one (.bound 1)))
      .truth = false := by decide

theorem rejects_nonscalar_result_body :
    check inferRule (.rule (.sumMap .scalar (.nil .scalar) (.boolean true) (.bound 0)))
      .truth = false := by decide

theorem rejects_unjustified_scalar_normalization :
    check inferRule (.rule (.sumMap .scalar (.cons .one (.nil .scalar)) (.bound 0) (.bound 0)))
      (.eq (.sum (.map (.cons .one (.nil .scalar)) (.bound 0)) (.bound 0)) .one)
      = false := by decide

end Concise.NativeJointFiniteChecks
