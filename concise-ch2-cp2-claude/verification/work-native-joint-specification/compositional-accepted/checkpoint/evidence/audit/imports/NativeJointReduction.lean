import NativeJointSubstitution

/-! Generic computation at the head of a typed term. Reduction is justified
for arbitrary scalar operations, including lawless models; it introduces no
algebraic or geometric rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointReduction
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution

def reduce : TypedTerm Γ a → TypedTerm Γ a
  | .fst (.pair s _) => s
  | .snd (.pair _ t) => t
  | .app (.lam body) t => substTerm (single t) body
  | .ite (.boolean true) s _ => s
  | .ite (.boolean false) _ t => t
  | .map .nil _ => .nil
  | .map (.cons h t) body => .cons (substTerm (single h) body) (.map t body)
  | .sum .nil _ => .zero
  | .sum (.cons h t) body => .add (substTerm (single h) body) (.sum t body)
  | t => t

theorem reduce_sound (ops : ScalarOps Scalar) (t : TypedTerm Γ a)
    (ρ : Env Scalar Index Γ) : evalTerm ops (reduce t) ρ = evalTerm ops t ρ := by
  cases t with
  | fst p => cases p <;> rfl
  | snd p => cases p <;> rfl
  | app f t =>
    cases f <;> try rfl
    exact singleTerm_sound ops _ t ρ
  | ite b s t =>
    cases b <;> try rfl
    rename_i b
    cases b <;> rfl
  | map xs body =>
    cases xs <;> try rfl
    simp only [reduce, evalTerm, List.map_cons, singleTerm_sound]
  | sum xs body =>
    cases xs <;> try rfl
    simp only [reduce, evalTerm, List.foldr_cons, singleTerm_sound]
  | _ => rfl

end Concise.NativeJointReduction
