import Concise.NativeGeometryCore

/-! A checked linear combination of scalar equality premises. The certificate
supplies arbitrary term multipliers; the existing guarded normalizer checks the
resulting identity. No distinguished geometric law is an input to the rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeIdealCore
open NativeGeometryCore

abbrev Equation := Term × Term

def difference (a b : Term) : Term := .add a (.neg b)

def diff (e : Equation) : Term := difference e.1 e.2

/-- The public checker separately requires exact lengths, so unmatched suffixes
cannot be discarded by a successful certificate. -/
def combination : List Equation → List Term → Term
  | [], _ => .zero
  | _ :: _, [] => .zero
  | e :: es, m :: ms => .add (.mul m (diff e)) (combination es ms)

def check (guards : Context) (equations : List Equation)
    (multipliers : List Term) (a b : Term) : Bool :=
  decide (equations.length = multipliers.length) &&
    checkEq guards (difference a b) (combination equations multipliers)

theorem transitivity_accepted :
    check [] [(.var 0, .var 1), (.var 1, .var 2)] [.one, .one]
      (.var 0) (.var 2) = true := by decide

theorem wrong_multiplier_rejected :
    check [] [(.var 0, .var 1), (.var 1, .var 2)] [.one, .neg .one]
      (.var 0) (.var 2) = false := by decide

theorem wrong_conclusion_rejected :
    check [] [(.var 0, .var 1), (.var 1, .var 2)] [.one, .one]
      (.var 0) .one = false := by decide

theorem missing_multiplier_rejected :
    check [] [(.var 0, .var 1)] [] .zero .zero = false := by decide

theorem extra_multiplier_rejected :
    check [] [] [.one] .zero .zero = false := by decide

theorem inverse_multiplier_accepted :
    check [.var 2] [(.var 0, .var 1)] [.inv (.var 2)]
      (.mul (.var 0) (.inv (.var 2)))
      (.mul (.var 1) (.inv (.var 2))) = true := by decide

theorem inverse_multiplier_without_guard_rejected :
    check [] [(.var 0, .var 1)] [.inv (.var 2)]
      (.mul (.var 0) (.inv (.var 2)))
      (.mul (.var 1) (.inv (.var 2))) = false := by decide

end Concise.NativeIdealCore
