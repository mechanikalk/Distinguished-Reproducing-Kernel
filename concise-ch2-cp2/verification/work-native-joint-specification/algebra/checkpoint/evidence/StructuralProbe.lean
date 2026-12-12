import NativeJointExtensibleChecker
import Concise.NativeEqualityCore

/-! Generic scalar reflection with explicit typed atoms and checked hypothesis
indices. This executable rule has no geometric theorem cases or truth fields. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointScalarReflectionProbe
open NativeJointSyntax NativeJointElaboration

abbrev ScalarTerm (Γ : List Ty) := TypedTerm Γ .scalar
abbrev ArithmeticTerm := NativeGeometryCore.Term
abbrev Equation := NativeIdealCore.Equation

def atomIndex (t : ScalarTerm Γ) : List (ScalarTerm Γ) → Option Nat
  | [] => none
  | a :: atoms => if t = a then some 0 else (atomIndex t atoms).map Nat.succ

def reify (atoms : List (ScalarTerm Γ)) : ScalarTerm Γ → Option ArithmeticTerm
  | .zero => some .zero
  | .one => some .one
  | .neg t => (reify atoms t).map .neg
  | .add s t => do return .add (← reify atoms s) (← reify atoms t)
  | .mul s t => do return .mul (← reify atoms s) (← reify atoms t)
  | .inv t => (reify atoms t).map .inv
  | .star t => (reify atoms t).map .conj
  | t => (atomIndex t atoms).map .var

termination_by structural t => t

def formulaAt : List (TypedFormula Γ) → Nat → Option (TypedFormula Γ)
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: Δ, n + 1 => formulaAt Δ n

def equation (atoms : List (ScalarTerm Γ)) : TypedFormula Γ → Option Equation
  | .eq (a := .scalar) s t => do return (← reify atoms s, ← reify atoms t)
  | _ => none

def guardTerm (atoms : List (ScalarTerm Γ)) : TypedFormula Γ → Option ArithmeticTerm
  | .imp (.eq (a := .scalar) t .zero) .falsity => reify atoms t
  | _ => none

def selected {α : Type} (extract : TypedFormula Γ → Option α)
    (Δ : List (TypedFormula Γ)) : List Nat → Option (List α)
  | [] => some []
  | i :: indices => do
      let p ← formulaAt Δ i
      let a ← extract p
      let rest ← selected extract Δ indices
      return a :: rest

def scalar (Γ : List Ty) (t : Term) : Option (ScalarTerm Γ) := do
  expect .scalar (← elaborate Γ t)

def atomTerms (Γ : List Ty) : List Term → Option (List (ScalarTerm Γ))
  | [] => some []
  | t :: ts => do return (← scalar Γ t) :: (← atomTerms Γ ts)

structure RuleCode where
  atoms : List Term
  equationIndices : List Nat
  guardIndices : List Nat
  proof : NativeEqualityCore.Proof
  left : Term
  right : Term

def inferTyped (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices guardIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) : Option (TypedFormula Γ) := do
  let a ← reify atoms s
  let b ← reify atoms t
  let equations ← selected (equation atoms) Δ equationIndices
  let guards ← selected (guardTerm atoms) Δ guardIndices
  if NativeEqualityCore.check guards equations proof a b then some (.eq s t) else none

def inferRule : NativeJointExtensible.RuleInference RuleCode := fun Γ Δ code => do
  let atoms ← atomTerms Γ code.atoms
  let s ← scalar Γ code.left
  let t ← scalar Γ code.right
  inferTyped atoms Δ code.equationIndices code.guardIndices code.proof s t

end Concise.NativeJointScalarReflectionProbe
