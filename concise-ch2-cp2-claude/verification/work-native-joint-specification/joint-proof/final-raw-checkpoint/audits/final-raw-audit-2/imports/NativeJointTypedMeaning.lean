import NativeJointElaboration

/-! Total interpretation of intrinsically typed syntax. Scalar operations are
explicit model data; no algebraic laws or nonempty index carrier are assumed. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointTypedMeaning
open NativeJointSyntax NativeJointElaboration
universe u

def Carrier (Scalar Index : Type u) : Ty → Type u
  | .scalar => Scalar
  | .boolean => ULift.{u} Bool
  | .index => Index
  | .prod a b => Carrier Scalar Index a × Carrier Scalar Index b
  | .arrow a b => Carrier Scalar Index a → Carrier Scalar Index b
  | .list a => List (Carrier Scalar Index a)

structure ScalarOps (Scalar : Type u) where
  zero : Scalar
  one : Scalar
  neg : Scalar → Scalar
  add : Scalar → Scalar → Scalar
  mul : Scalar → Scalar → Scalar
  inv : Scalar → Scalar
  star : Scalar → Scalar

inductive Env (Scalar Index : Type u) : List Ty → Type u where
  | nil : Env Scalar Index []
  | cons : Carrier Scalar Index a → Env Scalar Index Γ → Env Scalar Index (a :: Γ)

def Env.get : Env Scalar Index Γ → Var Γ a → Carrier Scalar Index a
  | .cons x _, .zero => x
  | .cons _ ρ, .succ v => ρ.get v

def evalTerm (ops : ScalarOps Scalar) : TypedTerm Γ a → Env Scalar Index Γ → Carrier Scalar Index a
  | .bound v, ρ => ρ.get v
  | .zero, _ => ops.zero
  | .one, _ => ops.one
  | .boolean b, _ => ⟨b⟩
  | .neg t, ρ => ops.neg (evalTerm ops t ρ)
  | .add a b, ρ => ops.add (evalTerm ops a ρ) (evalTerm ops b ρ)
  | .mul a b, ρ => ops.mul (evalTerm ops a ρ) (evalTerm ops b ρ)
  | .inv t, ρ => ops.inv (evalTerm ops t ρ)
  | .star t, ρ => ops.star (evalTerm ops t ρ)
  | .pair a b, ρ => (evalTerm ops a ρ, evalTerm ops b ρ)
  | .fst t, ρ => (evalTerm ops t ρ).1
  | .snd t, ρ => (evalTerm ops t ρ).2
  | .lam t, ρ => fun x => evalTerm ops t (.cons x ρ)
  | .app f t, ρ => evalTerm ops f ρ (evalTerm ops t ρ)
  | .nil, _ => []
  | .cons a xs, ρ => evalTerm ops a ρ :: evalTerm ops xs ρ
  | .map xs body, ρ => (evalTerm ops xs ρ).map (fun x => evalTerm ops body (.cons x ρ))
  | .sum xs body, ρ => (evalTerm ops xs ρ).foldr
      (fun x acc => ops.add (evalTerm ops body (.cons x ρ)) acc) ops.zero
  | .ite c a b, ρ => if (evalTerm ops c ρ).down then evalTerm ops a ρ else evalTerm ops b ρ

def evalFormula (ops : ScalarOps Scalar) : TypedFormula Γ → Env Scalar Index Γ → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .eq a b, ρ => evalTerm ops a ρ = evalTerm ops b ρ
  | .conj p q, ρ => evalFormula ops p ρ ∧ evalFormula ops q ρ
  | .imp p q, ρ => evalFormula ops p ρ → evalFormula ops q ρ
  | .all a p, ρ => ∀ x : Carrier Scalar Index a, evalFormula ops p (.cons x ρ)
  | .ex a p, ρ => ∃ x : Carrier Scalar Index a, evalFormula ops p (.cons x ρ)

/-- Interpretation requires successful generic elaboration; this is a proposition,
not a computable truth test or a proof-acceptance rule. -/
def RawHolds (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ) (f : Formula) : Prop :=
  ∃ typed, elaborateFormula Γ f = some typed ∧ evalFormula ops typed ρ

theorem eval_identity (ops : ScalarOps Scalar) (ρ : Env Scalar Index Γ)
    (x : Carrier Scalar Index a) :
    evalTerm ops (TypedTerm.lam (.bound (.zero : Var (a :: Γ) a))) ρ x = x := rfl

theorem empty_index_universal (ops : ScalarOps Scalar) :
    evalFormula (Index := PEmpty) ops (.all .index .falsity) .nil := by
  intro x
  exact PEmpty.elim x

theorem empty_index_no_witness (ops : ScalarOps Scalar) :
    ¬ evalFormula (Index := PEmpty) ops (.ex .index .truth) .nil := by
  intro ⟨x, _⟩
  exact PEmpty.elim x

end Concise.NativeJointTypedMeaning
