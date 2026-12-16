import NativeJointSubstitution

/-! Generic semantic rules for Boolean cases and finite lists. These validity
proofs justify later proof-checker extensions; they are not yet accepted proof
tags in the frozen logical checker. No scalar algebraic laws are assumed. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointComputationRules
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution

theorem map_nil (ops : ScalarOps Scalar) (body : TypedTerm (a :: Γ) b)
    (ρ : Env Scalar Index Γ) :
    evalTerm ops (.map .nil body) ρ = evalTerm ops (.nil : TypedTerm Γ (.list b)) ρ := rfl

theorem map_cons (ops : ScalarOps Scalar) (body : TypedTerm (a :: Γ) b)
    (head : TypedTerm Γ a) (tail : TypedTerm Γ (.list a)) (ρ : Env Scalar Index Γ) :
    evalTerm ops (.map (.cons head tail) body) ρ =
      evalTerm ops (.cons (substTerm (single head) body) (.map tail body)) ρ := by
  simp only [evalTerm, List.map_cons, singleTerm_sound]

theorem sum_nil (ops : ScalarOps Scalar) (body : TypedTerm (a :: Γ) .scalar)
    (ρ : Env Scalar Index Γ) :
    evalTerm ops (.sum .nil body) ρ = evalTerm ops (.zero : TypedTerm Γ .scalar) ρ := rfl

theorem sum_cons (ops : ScalarOps Scalar) (body : TypedTerm (a :: Γ) .scalar)
    (head : TypedTerm Γ a) (tail : TypedTerm Γ (.list a)) (ρ : Env Scalar Index Γ) :
    evalTerm ops (.sum (.cons head tail) body) ρ =
      evalTerm ops (.add (substTerm (single head) body) (.sum tail body)) ρ := by
  simp only [evalTerm, List.foldr_cons, singleTerm_sound]

theorem ite_true (ops : ScalarOps Scalar) (s t : TypedTerm Γ a) (ρ : Env Scalar Index Γ) :
    evalTerm ops (.ite (.boolean true) s t) ρ = evalTerm ops s ρ := rfl

theorem ite_false (ops : ScalarOps Scalar) (s t : TypedTerm Γ a) (ρ : Env Scalar Index Γ) :
    evalTerm ops (.ite (.boolean false) s t) ρ = evalTerm ops t ρ := rfl

def booleanCases (p : TypedFormula (.boolean :: Γ)) : TypedFormula Γ :=
  .imp (substFormula (single (.boolean true)) p)
    (.imp (substFormula (single (.boolean false)) p) (.all .boolean p))

theorem booleanCases_sound (ops : ScalarOps Scalar) (p : TypedFormula (.boolean :: Γ))
    (ρ : Env Scalar Index Γ) : evalFormula ops (booleanCases p) ρ := by
  intro ht hf x
  cases x with
  | up b =>
    cases b with
    | false => exact (singleFormula_sound ops p (.boolean false) ρ).mp hf
    | true => exact (singleFormula_sound ops p (.boolean true) ρ).mp ht

def tailSubstitution : Substitution (.list a :: Γ) (.list a :: a :: Γ)
  | _, .zero => .bound .zero
  | _, .succ v => .bound (.succ (.succ v))

def consSubstitution : Substitution (.list a :: Γ) (.list a :: a :: Γ)
  | _, .zero => .cons (.bound (.succ .zero)) (.bound .zero)
  | _, .succ v => .bound (.succ (.succ v))

def listInduction (p : TypedFormula (.list a :: Γ)) : TypedFormula Γ :=
  .imp (substFormula (single .nil) p)
    (.imp (.all a (.all (.list a)
      (.imp (substFormula tailSubstitution p) (substFormula consSubstitution p))))
      (.all (.list a) p))

theorem listInduction_sound (ops : ScalarOps Scalar) (p : TypedFormula (.list a :: Γ))
    (ρ : Env Scalar Index Γ) : evalFormula ops (listInduction p) ρ := by
  intro base step xs
  induction xs with
  | nil => exact (singleFormula_sound ops p .nil ρ).mp base
  | cons x xs ih =>
    have ht := substFormula_sound ops p tailSubstitution (.cons xs ρ) (.cons xs (.cons x ρ))
      (fun v => by cases v <;> rfl)
    have hc := substFormula_sound ops p consSubstitution (.cons (x :: xs) ρ) (.cons xs (.cons x ρ))
      (fun v => by cases v <;> rfl)
    exact hc.mp (step x xs (ht.mpr ih))

end Concise.NativeJointComputationRules
