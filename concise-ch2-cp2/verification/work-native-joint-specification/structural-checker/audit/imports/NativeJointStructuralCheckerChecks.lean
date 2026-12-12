import NativeJointStructuralCheckerCorrect
import NativeJointBooleanCheckerChecks

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralCheckerChecks
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointExtensible
open NativeJointStructuralEquality NativeJointStructuralChecker

def agrees (testCase : String × Proof Bool × Formula × Bool) : Bool :=
  (NativeJointStructuralChecker.check NativeJointBooleanCheckerChecks.infer
    testCase.2.1 testCase.2.2.1 == testCase.2.2.2) &&
  (NativeJointBooleanChecker.check NativeJointBooleanCheckerChecks.infer
    testCase.2.1 testCase.2.2.1 == testCase.2.2.2)

theorem all_existing_examples :
    NativeJointBooleanCheckerChecks.examples.all agrees = true := by decide

theorem variable_index_distinguished : termEq (.bound 0) (.bound 1) = false := by decide
theorem free_bound_distinguished : termEq (.free 0) (.bound 0) = false := by decide
theorem lambda_domain_distinguished :
    termEq (.lam .scalar (.bound 0)) (.lam .index (.bound 0)) = false := by decide
theorem quantifier_domain_distinguished :
    formulaEq (.all .scalar .truth) (.all .index .truth) = false := by decide
theorem all_ex_distinguished :
    formulaEq (.all .scalar .truth) (.ex .scalar .truth) = false := by decide
theorem map_sum_distinguished :
    termEq (.map (.nil .scalar) .one) (.sum (.nil .scalar) .one) = false := by decide
theorem branch_order_distinguished :
    termEq (.ite (.boolean true) .zero .one) (.ite (.boolean true) .one .zero) = false := by decide
theorem pair_order_distinguished : termEq (.pair .zero .one) (.pair .one .zero) = false := by decide
theorem nested_binder_identity :
    formulaEq (.all .index (.ex .scalar (.eq (.bound 1) (.bound 1))))
      (.all .index (.ex .scalar (.eq (.bound 1) (.bound 1)))) = true := by decide

end Concise.NativeJointStructuralCheckerChecks
