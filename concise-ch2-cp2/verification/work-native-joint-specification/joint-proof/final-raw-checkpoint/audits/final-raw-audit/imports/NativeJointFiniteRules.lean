import NativeJointSubstitution

/-! Finite-sum congruence and map fusion for arbitrary scalar operations.
These preserve the literal right fold and require no additive, multiplicative,
geometric or nonempty-index laws. The congruence premise stays explicit. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointFiniteRules
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution

/-- Replace the mapped element while preserving every surrounding variable. -/
def mapSubstitution (body : TypedTerm (a :: Γ) b) : Substitution (b :: Γ) (a :: Γ)
  | _, .zero => body
  | _, .succ v => .bound (.succ v)

theorem mapSubstitution_sound (ops : ScalarOps Scalar)
    (body : TypedTerm (a :: Γ) b) (result : TypedTerm (b :: Γ) c)
    (ρ : Env Scalar Index Γ) (x : Carrier Scalar Index a) :
    evalTerm ops (substTerm (mapSubstitution body) result) (.cons x ρ) =
      evalTerm ops result (.cons (evalTerm ops body (.cons x ρ)) ρ) := by
  apply substTerm_sound
  intro d v
  cases v <;> rfl

def sumCongruence (xs : TypedTerm Γ (.list a))
    (left right : TypedTerm (a :: Γ) .scalar) : TypedFormula Γ :=
  .imp (.all a (.eq left right)) (.eq (.sum xs left) (.sum xs right))

theorem sumCongruence_sound (ops : ScalarOps Scalar)
    (xs : TypedTerm Γ (.list a)) (left right : TypedTerm (a :: Γ) .scalar)
    (ρ : Env Scalar Index Γ) : evalFormula ops (sumCongruence xs left right) ρ := by
  intro h
  change (evalTerm ops xs ρ).foldr
      (fun x acc => ops.add (evalTerm ops left (.cons x ρ)) acc) ops.zero =
    (evalTerm ops xs ρ).foldr
      (fun x acc => ops.add (evalTerm ops right (.cons x ρ)) acc) ops.zero
  induction evalTerm ops xs ρ with
  | nil => rfl
  | cons x rest ih => exact congrArgTwo ops.add (h x) ih

def sumMap (xs : TypedTerm Γ (.list a)) (body : TypedTerm (a :: Γ) b)
    (result : TypedTerm (b :: Γ) .scalar) : TypedFormula Γ :=
  .eq (.sum (.map xs body) result)
    (.sum xs (substTerm (mapSubstitution body) result))

theorem sumMap_sound (ops : ScalarOps Scalar)
    (xs : TypedTerm Γ (.list a)) (body : TypedTerm (a :: Γ) b)
    (result : TypedTerm (b :: Γ) .scalar) (ρ : Env Scalar Index Γ) :
    evalFormula ops (sumMap xs body result) ρ := by
  change ((evalTerm ops xs ρ).map (fun x => evalTerm ops body (.cons x ρ))).foldr
      (fun x acc => ops.add (evalTerm ops result (.cons x ρ)) acc) ops.zero =
    (evalTerm ops xs ρ).foldr
      (fun x acc => ops.add
        (evalTerm ops (substTerm (mapSubstitution body) result) (.cons x ρ)) acc) ops.zero
  induction evalTerm ops xs ρ with
  | nil => rfl
  | cons x rest ih =>
    exact congrArgTwo ops.add (mapSubstitution_sound ops body result ρ x).symm ih

end Concise.NativeJointFiniteRules
