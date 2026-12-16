import NativeJointExtensibleChecker
import NativeJointComputationRules

/-! A first concrete, model-uniform inference system: finite-list computation,
Boolean computation/cases and unrestricted finite-list induction. Raw payloads
are elaborated in their exact binder context; every inferred conclusion is
proved from generic evaluation, without scalar or geometric laws. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointComputationInference
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointExtensible

inductive RuleCode where
  | mapNil : Ty → Term → RuleCode
  | mapCons : Ty → Term → Term → Term → RuleCode
  | sumNil : Ty → Term → RuleCode
  | sumCons : Ty → Term → Term → Term → RuleCode
  | iteTrue : Term → Term → RuleCode
  | iteFalse : Term → Term → RuleCode
  | booleanCases : Formula → RuleCode
  | listInduction : Ty → Formula → RuleCode

/-- Only typed syntax is carried; these constructors contain no truth fields. -/
inductive CheckedRule (Γ : List Ty) where
  | mapNil (body : TypedTerm (a :: Γ) b) : CheckedRule Γ
  | mapCons (body : TypedTerm (a :: Γ) b) (head : TypedTerm Γ a)
      (tail : TypedTerm Γ (.list a)) : CheckedRule Γ
  | sumNil (body : TypedTerm (a :: Γ) .scalar) : CheckedRule Γ
  | sumCons (body : TypedTerm (a :: Γ) .scalar) (head : TypedTerm Γ a)
      (tail : TypedTerm Γ (.list a)) : CheckedRule Γ
  | iteTrue (left right : TypedTerm Γ a) : CheckedRule Γ
  | iteFalse (left right : TypedTerm Γ a) : CheckedRule Γ
  | booleanCases (body : TypedFormula (.boolean :: Γ)) : CheckedRule Γ
  | listInduction (body : TypedFormula (.list a :: Γ)) : CheckedRule Γ

def conclusion : CheckedRule Γ → TypedFormula Γ
  | .mapNil body => .eq (.map .nil body) .nil
  | .mapCons body head tail =>
      .eq (.map (.cons head tail) body)
        (.cons (substTerm (single head) body) (.map tail body))
  | .sumNil body => .eq (.sum .nil body) .zero
  | .sumCons body head tail =>
      .eq (.sum (.cons head tail) body)
        (.add (substTerm (single head) body) (.sum tail body))
  | .iteTrue left right => .eq (.ite (.boolean true) left right) left
  | .iteFalse left right => .eq (.ite (.boolean false) left right) right
  | .booleanCases body => NativeJointComputationRules.booleanCases body
  | .listInduction body => NativeJointComputationRules.listInduction body

def elaborateRule (Γ : List Ty) : RuleCode → Option (CheckedRule Γ)
  | .mapNil a body => do
      let ⟨_, body⟩ ← elaborate (a :: Γ) body
      return .mapNil body
  | .mapCons a body head tail => do
      let ⟨_, body⟩ ← elaborate (a :: Γ) body
      let head ← expect a (← elaborate Γ head)
      let tail ← expect (.list a) (← elaborate Γ tail)
      return .mapCons body head tail
  | .sumNil a body => do
      let body ← expect .scalar (← elaborate (a :: Γ) body)
      return .sumNil body
  | .sumCons a body head tail => do
      let body ← expect .scalar (← elaborate (a :: Γ) body)
      let head ← expect a (← elaborate Γ head)
      let tail ← expect (.list a) (← elaborate Γ tail)
      return .sumCons body head tail
  | .iteTrue left right => do
      let ⟨a, left⟩ ← elaborate Γ left
      let right ← expect a (← elaborate Γ right)
      return .iteTrue left right
  | .iteFalse left right => do
      let ⟨a, left⟩ ← elaborate Γ left
      let right ← expect a (← elaborate Γ right)
      return .iteFalse left right
  | .booleanCases body => do
      return .booleanCases (← elaborateFormula (.boolean :: Γ) body)
  | .listInduction a body => do
      return .listInduction (← elaborateFormula (.list a :: Γ) body)

def inferRule : RuleInference RuleCode := fun Γ _ code =>
  (elaborateRule Γ code).map conclusion

theorem conclusion_sound (ops : ScalarOps Scalar) (r : CheckedRule Γ)
    (ρ : Env Scalar Index Γ) : evalFormula ops (conclusion r) ρ := by
  cases r with
  | mapNil body => exact NativeJointComputationRules.map_nil ops body ρ
  | mapCons body head tail => exact NativeJointComputationRules.map_cons ops body head tail ρ
  | sumNil body => exact NativeJointComputationRules.sum_nil ops body ρ
  | sumCons body head tail => exact NativeJointComputationRules.sum_cons ops body head tail ρ
  | iteTrue left right => exact NativeJointComputationRules.ite_true ops left right ρ
  | iteFalse left right => exact NativeJointComputationRules.ite_false ops left right ρ
  | booleanCases body => exact NativeJointComputationRules.booleanCases_sound ops body ρ
  | listInduction body => exact NativeJointComputationRules.listInduction_sound ops body ρ

theorem inferRule_sound (ops : ScalarOps Scalar) :
    RuleSound (Index := Index) ops inferRule := by
  intro Γ Δ code p hi ρ _
  unfold inferRule at hi
  cases he : elaborateRule Γ code with
  | none => simp only [he, Option.map_none, Option.noConfusion] at hi
  | some r =>
    rw [he] at hi
    have hp : conclusion r = p := Option.some.inj hi
    subst p
    exact conclusion_sound ops r ρ

theorem checked_sound (ops : ScalarOps Scalar) (proof : Proof RuleCode) (formula : Formula)
    (h : check inferRule proof formula = true) :
    RawHolds (Index := Index) ops .nil formula :=
  check_sound ops (inferRule_sound ops) proof formula h

end Concise.NativeJointComputationInference
