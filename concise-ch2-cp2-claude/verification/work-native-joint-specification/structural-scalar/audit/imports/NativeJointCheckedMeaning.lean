import NativeJointElaborationCorrect
import NativeJointTypedMeaning

set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointTypedMeaning
open NativeJointSyntax NativeJointElaboration

/-- A total interpretation of a well-formed raw formula. Formation alone
supplies no proof that the interpreted proposition holds. -/
def interpretFormula (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (p : Formula) (h : wellFormed Γ p = true) : Prop :=
  evalFormula ops (ofWellFormed Γ p h) ρ

theorem rawHolds_iff_interpret (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (p : Formula) (h : wellFormed Γ p = true) :
    RawHolds ops ρ p ↔ interpretFormula ops ρ p h := by
  cases e : elaborateFormula Γ p with
  | none => simp [elaborateFormula_formation, e] at h
  | some v => simp [RawHolds, interpretFormula, ofWellFormed, e]

theorem interpret_proof_irrel (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (p : Formula) (h₁ h₂ : wellFormed Γ p = true) :
    interpretFormula ops ρ p h₁ = interpretFormula ops ρ p h₂ := rfl

theorem beta (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (body : TypedTerm (a :: Γ) b) (arg : TypedTerm Γ a) :
    evalTerm ops (.app (.lam body) arg) ρ =
      evalTerm ops body (.cons (evalTerm ops arg ρ) ρ) := rfl

theorem map_empty (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (body : TypedTerm (a :: Γ) b) :
    evalTerm ops (.map (.nil : TypedTerm Γ (.list a)) body) ρ = [] := rfl

theorem sum_empty (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (body : TypedTerm (a :: Γ) .scalar) :
    evalTerm ops (.sum (.nil : TypedTerm Γ (.list a)) body) ρ = ops.zero := rfl

theorem ill_typed_lambda_rejected :
    (elaborate [] (.lam .index (.add (.bound 0) .one))).isSome = false := by decide

theorem nested_binder_types_preserved :
    (elaborate [] (.lam .index (.lam .scalar (.bound 1)))).map Sigma.fst =
      some (.arrow .index (.arrow .scalar .index)) := by decide

theorem map_binds_only_body :
    (elaborate [.list .index] (.map (.bound 0) (.bound 0))).map Sigma.fst =
      some (.list .index) := by decide

end Concise.NativeJointTypedMeaning
