import NativeJointComputationInference

/-! Kernel-evaluated generic computation checks, including rule leaves beneath
binders and rejection of ill-scoped/ill-typed or mismatched conclusions. -/
namespace Concise.NativeJointComputationChecks
open NativeJointSyntax NativeJointExtensible NativeJointComputationInference

theorem accepts_map_nil :
    check inferRule (.rule (.mapNil .index (.bound 0)))
      (.eq (.map (.nil .index) (.bound 0)) (.nil .index)) = true := by decide

theorem accepts_map_cons_under_binder :
    check inferRule (.allIntro (.rule (.mapCons .scalar (.bound 1) .one (.nil .scalar))))
      (.all .scalar (.eq (.map (.cons .one (.nil .scalar)) (.bound 1))
        (.cons (.bound 0) (.map (.nil .scalar) (.bound 1))))) = true := by decide

theorem rejects_captured_map_body :
    check inferRule (.allIntro (.rule (.mapCons .scalar (.bound 0) .one (.nil .scalar))))
      (.all .scalar (.eq (.map (.cons .one (.nil .scalar)) (.bound 1))
        (.cons (.bound 0) (.map (.nil .scalar) (.bound 1))))) = false := by decide

theorem accepts_sum_nil :
    check inferRule (.rule (.sumNil .index .one))
      (.eq (.sum (.nil .index) .one) .zero) = true := by decide

theorem accepts_sum_cons_under_binder :
    check inferRule (.allIntro (.rule (.sumCons .scalar (.bound 1) .one (.nil .scalar))))
      (.all .scalar (.eq (.sum (.cons .one (.nil .scalar)) (.bound 1))
        (.add (.bound 0) (.sum (.nil .scalar) (.bound 1))))) = true := by decide

theorem accepts_ite_true_at_index_type :
    check inferRule (.allIntro (.rule (.iteTrue (.bound 0) (.bound 0))))
      (.all .index (.eq (.ite (.boolean true) (.bound 0) (.bound 0)) (.bound 0))) = true := by decide

theorem accepts_ite_false :
    check inferRule (.rule (.iteFalse .zero .one))
      (.eq (.ite (.boolean false) .zero .one) .one) = true := by decide

theorem accepts_boolean_cases :
    check inferRule (.rule (.booleanCases (.eq (.bound 0) (.boolean true))))
      (.imp (.eq (.boolean true) (.boolean true))
        (.imp (.eq (.boolean false) (.boolean true))
          (.all .boolean (.eq (.bound 0) (.boolean true))))) = true := by decide

def listInductionFormula : Formula :=
  .imp (.eq (.nil .scalar) (.nil .scalar))
    (.imp (.all .scalar (.all (.list .scalar)
      (.imp (.eq (.bound 0) (.bound 0))
        (.eq (.cons (.bound 1) (.bound 0)) (.cons (.bound 1) (.bound 0))))))
      (.all (.list .scalar) (.eq (.bound 0) (.bound 0))))

theorem accepts_list_induction_under_binder :
    check inferRule (.allIntro (.rule (.listInduction .scalar (.eq (.bound 0) (.bound 0)))))
      (.all .index listInductionFormula) = true := by decide

theorem rejects_out_of_scope_map_body :
    check inferRule (.allIntro (.rule (.mapNil .scalar (.bound 2))))
      (.all .scalar (.eq (.map (.nil .scalar) (.bound 0)) (.nil .scalar))) = false := by decide

theorem rejects_out_of_scope_boolean_body :
    check inferRule (.rule (.booleanCases (.eq (.bound 1) (.bound 1)))) .truth = false := by decide

theorem rejects_out_of_scope_induction_body :
    check inferRule (.rule (.listInduction .scalar (.eq (.bound 1) (.bound 1))))
      listInductionFormula = false := by decide

theorem rejects_nonscalar_sum_body :
    check inferRule (.rule (.sumNil .index (.bound 0)))
      (.eq (.sum (.nil .index) .one) .zero) = false := by decide

theorem rejects_mismatched_map_element_type :
    check inferRule (.rule (.mapCons .index (.bound 0) .one (.nil .index))) .truth = false := by decide

theorem rejects_mismatched_ite_branches :
    check inferRule (.rule (.iteTrue .zero (.boolean true))) .truth = false := by decide

theorem rejects_wrong_ite_conclusion :
    check inferRule (.rule (.iteTrue .zero .one))
      (.eq (.ite (.boolean true) .zero .one) .one) = false := by decide

theorem rejects_scalar_law_as_computation :
    check inferRule (.rule (.iteTrue .zero .one)) (.eq .zero .one) = false := by decide

end Concise.NativeJointComputationChecks
