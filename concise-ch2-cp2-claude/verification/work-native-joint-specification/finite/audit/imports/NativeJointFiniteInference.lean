import NativeJointExtensibleChecker
import NativeJointFiniteRules

/-! Raw finite-sum rule payloads, checked in the actual binder context.
No payload contains a Lean proposition or proof. Sum congruence infers an
implication, so its universal equality premise must be proved separately. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointFiniteInference
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointExtensible NativeJointFiniteRules

inductive RuleCode where
  | sumCongruence : Ty → Term → Term → Term → RuleCode
  | sumMap : Ty → Term → Term → Term → RuleCode

inductive CheckedRule (Γ : List Ty) where
  | sumCongruence (xs : TypedTerm Γ (.list a))
      (left right : TypedTerm (a :: Γ) .scalar) : CheckedRule Γ
  | sumMap (xs : TypedTerm Γ (.list a)) (body : TypedTerm (a :: Γ) b)
      (result : TypedTerm (b :: Γ) .scalar) : CheckedRule Γ

def conclusion : CheckedRule Γ → TypedFormula Γ
  | .sumCongruence xs left right => sumCongruence xs left right
  | .sumMap xs body result => sumMap xs body result

def elaborateRule (Γ : List Ty) : RuleCode → Option (CheckedRule Γ)
  | .sumCongruence a xs left right => do
      let xs ← expect (.list a) (← elaborate Γ xs)
      let left ← expect .scalar (← elaborate (a :: Γ) left)
      let right ← expect .scalar (← elaborate (a :: Γ) right)
      return .sumCongruence xs left right
  | .sumMap a xs body result => do
      let xs ← expect (.list a) (← elaborate Γ xs)
      let ⟨b, body⟩ ← elaborate (a :: Γ) body
      let result ← expect .scalar (← elaborate (b :: Γ) result)
      return .sumMap xs body result

def inferRule : RuleInference RuleCode := fun Γ _ code =>
  (elaborateRule Γ code).map conclusion

theorem conclusion_sound (ops : ScalarOps Scalar) (r : CheckedRule Γ)
    (ρ : Env Scalar Index Γ) : evalFormula ops (conclusion r) ρ := by
  cases r with
  | sumCongruence xs left right => exact sumCongruence_sound ops xs left right ρ
  | sumMap xs body result => exact sumMap_sound ops xs body result ρ

theorem inferRule_sound (ops : ScalarOps Scalar) :
    RuleSound (Index := Index) ops inferRule := by
  intro Γ Δ code p hi ρ _
  unfold inferRule at hi
  cases he : elaborateRule Γ code with
  | none =>
    rw [he] at hi
    cases hi
  | some r =>
    rw [he] at hi
    have hp : conclusion r = p := Option.some.inj hi
    subst p
    exact conclusion_sound ops r ρ

theorem checked_sound (ops : ScalarOps Scalar) (proof : Proof RuleCode) (formula : Formula)
    (h : check inferRule proof formula = true) :
    RawHolds (Index := Index) ops .nil formula :=
  check_sound ops (inferRule_sound ops) proof formula h

end Concise.NativeJointFiniteInference
