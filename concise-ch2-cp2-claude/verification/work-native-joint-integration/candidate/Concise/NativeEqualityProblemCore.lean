import Concise.NativeEqualityCore

/-! Complete universally quantified conditional equations. All parameter
indices, nonzero guards, equality premises and both sides belong to the syntax. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeEqualityProblemCore
open NativeGeometryCore NativeIdealCore

structure Problem where
  parameters : List Nat
  guards : Context
  premises : List Equation
  left : Term
  right : Term

def check (proof : NativeEqualityCore.Proof) (problem : Problem) : Bool :=
  NativeEqualityCore.check problem.guards problem.premises proof problem.left problem.right

end Concise.NativeEqualityProblemCore
