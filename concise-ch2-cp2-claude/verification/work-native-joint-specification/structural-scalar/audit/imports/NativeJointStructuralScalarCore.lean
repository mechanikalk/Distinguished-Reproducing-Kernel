import NativeJointScalarReflectionCore
import NativeJointStructuralEquality

/-! Exact structural-comparison implementation of scalar reflection. The rule
code, first matching atom, premises, guards, arithmetic proof and target are unchanged. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralScalarCore
open NativeJointSyntax NativeJointElaboration
open NativeJointScalarReflectionCore (ScalarTerm ArithmeticTerm Equation RuleCode selected scalar atomTerms)

def atomIndex (t : ScalarTerm Γ) : List (ScalarTerm Γ) → Option Nat
  | [] => none
  | a :: atoms => if NativeJointStructuralEquality.termEq (eraseTerm t) (eraseTerm a) then some 0 else (atomIndex t atoms).map Nat.succ

def atomTerm {a : Ty} (atoms : List (ScalarTerm Γ))
    (t : TypedTerm Γ a) : Option ArithmeticTerm :=
  if h : a = .scalar then (atomIndex (cast (congrArg (TypedTerm Γ) h) t) atoms).map .var else none

def reifyAux (atoms : List (ScalarTerm Γ)) : {a : Ty} → TypedTerm Γ a → Option ArithmeticTerm
  | _, .zero => some .zero
  | _, .one => some .one
  | _, .neg t => (reifyAux atoms t).map .neg
  | _, .add s t => do return .add (← reifyAux atoms s) (← reifyAux atoms t)
  | _, .mul s t => do return .mul (← reifyAux atoms s) (← reifyAux atoms t)
  | _, .inv t => (reifyAux atoms t).map .inv
  | _, .star t => (reifyAux atoms t).map .conj
  | _, t => atomTerm atoms t
termination_by structural _ t => t

def reify (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) : Option ArithmeticTerm :=
  reifyAux atoms t

def equation (atoms : List (ScalarTerm Γ)) : TypedFormula Γ → Option Equation
  | .eq (a := .scalar) s t => do return (← reify atoms s, ← reify atoms t)
  | _ => none

def guardTerm (atoms : List (ScalarTerm Γ)) : TypedFormula Γ → Option ArithmeticTerm
  | .imp (.eq (a := .scalar) t .zero) .falsity => reify atoms t
  | _ => none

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

end Concise.NativeJointStructuralScalarCore
