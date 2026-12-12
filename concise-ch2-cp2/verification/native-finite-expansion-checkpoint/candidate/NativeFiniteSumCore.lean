import Concise.NativeEqualityProblemCore
import Concise.NativeUniquePairCore

/-! A generic finite-sum binder. Its body is a checked equality and its row
variables cannot occur in ambient hypotheses. The length is not fixed by syntax. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeFiniteSumCore
open NativeGeometryCore NativeIdealCore

structure Problem where
  parameters : List Nat
  binders : List Nat
  guards : Context
  premises : List Equation
  left : Term
  right : Term

def scopeTerms (p : Problem) : List Term :=
  p.guards ++ NativeUniquePairCore.equationTerms p.premises

def wellScoped (p : Problem) : Bool :=
  p.parameters.all (fun i => !p.binders.contains i) &&
    p.binders.all (fun i => independent i (scopeTerms p))

def check (proof : NativeEqualityCore.Proof) (p : Problem) : Bool :=
  wellScoped p && NativeEqualityCore.check p.guards p.premises proof p.left p.right

theorem variable_sum_accepted :
    check (.refl (.var 1)) ⟨[0], [1], [], [], .var 1, .var 1⟩ = true := by decide

theorem captured_premise_rejected :
    check (.premise 0) ⟨[0], [1], [], [(.var 1, .one)], .var 1, .one⟩ = false := by decide

theorem captured_guard_rejected :
    check (.refl (.var 1)) ⟨[0], [1], [.var 1], [], .var 1, .var 1⟩ = false := by decide

theorem captured_parameter_rejected :
    check (.refl (.var 1)) ⟨[1], [1], [], [], .var 1, .var 1⟩ = false := by decide

theorem false_body_rejected :
    check (.refl .zero) ⟨[], [1], [], [], .zero, .one⟩ = false := by decide

end Concise.NativeFiniteSumCore
