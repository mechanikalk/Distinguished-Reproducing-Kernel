import NativeJointStructuralChecker
import NativeJointStructuralEqualityCorrect
import NativeJointBooleanCheckerSoundness
import NativeJointBooleanCheckerEquivalence

/-! Exact comparison and soundness for the structural equality optimization.
The theorem applies to every rule inference function, context and raw proof. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralChecker
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference RuleSound)
open NativeJointBooleanChecker (provided)
open NativeJointStructuralEquality (typedFormulaEq_eq_decide)

set_option linter.unusedSimpArgs false in
theorem checkTyped_eq_boolean (inferRule : RuleInference RuleCode)
    (Γ : List Ty) (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) (proof : Proof RuleCode) :
    checkTyped inferRule Γ Δ p proof =
      NativeJointBooleanChecker.checkTyped inferRule Γ Δ p proof := by
  induction proof generalizing Γ with
  | rule code => simp [checkTyped, NativeJointBooleanChecker.checkTyped, typedFormulaEq_eq_decide]
  | hyp n => simp [checkTyped, NativeJointBooleanChecker.checkTyped, typedFormulaEq_eq_decide]
  | truth => exact typedFormulaEq_eq_decide _ _
  | absurd d ih => simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | conjIntro dp dq ihp ihq =>
    cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, ihp, ihq]
  | conjLeft other d ih => simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | conjRight other d ih => simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | impIntro d ih => cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | impElim premise di dp ihi ihp => simp [checkTyped, NativeJointBooleanChecker.checkTyped, ihi, ihp]
  | allIntro d ih => cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | allElim a body argument d ih =>
    simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih, typedFormulaEq_eq_decide]
  | exIntro argument d ih => cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | exElim a body de db ihe ihb => simp [checkTyped, NativeJointBooleanChecker.checkTyped, ihe, ihb]
  | eqRefl => cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, typedFormulaEq_eq_decide]
  | eqSymm d ih => cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, ih]
  | eqTrans middle ds dt ihs iht =>
    cases p <;> simp [checkTyped, NativeJointBooleanChecker.checkTyped, ihs, iht]
  | eqSubst a body left right de dp ihe ihp =>
    simp [checkTyped, NativeJointBooleanChecker.checkTyped, ihe, ihp, typedFormulaEq_eq_decide]
  | beta =>
    simp only [checkTyped, NativeJointBooleanChecker.checkTyped]
    split <;> simp_all [typedFormulaEq_eq_decide]
  | fstPair =>
    simp only [checkTyped, NativeJointBooleanChecker.checkTyped]
    split <;> simp_all [typedFormulaEq_eq_decide]
  | sndPair =>
    simp only [checkTyped, NativeJointBooleanChecker.checkTyped]
    split <;> simp_all [typedFormulaEq_eq_decide]
  | prodExt ds dt ihs iht =>
    simp only [checkTyped, NativeJointBooleanChecker.checkTyped]
    split <;> simp_all
  | funExt d ih =>
    simp only [checkTyped, NativeJointBooleanChecker.checkTyped]
    split <;> simp_all

theorem check_eq_boolean (inferRule : RuleInference RuleCode)
    (proof : Proof RuleCode) (formula : Formula) :
    check inferRule proof formula = NativeJointBooleanChecker.check inferRule proof formula := by
  simp only [check, NativeJointBooleanChecker.check, checkTyped_eq_boolean]

theorem check_eq_old (inferRule : RuleInference RuleCode)
    (proof : Proof RuleCode) (formula : Formula) :
    check inferRule proof formula = NativeJointExtensible.check inferRule proof formula := by
  rw [check_eq_boolean, NativeJointBooleanChecker.check_eq_old]

theorem check_sound {Scalar Index : Type u} (ops : ScalarOps Scalar)
    (inferRule : RuleInference RuleCode) (hr : RuleSound (Index := Index) ops inferRule)
    (proof : Proof RuleCode) (formula : Formula)
    (h : check inferRule proof formula = true) : RawHolds (Index := Index) ops .nil formula := by
  rw [check_eq_boolean] at h
  exact NativeJointBooleanChecker.check_sound ops hr proof formula h

end Concise.NativeJointStructuralChecker
