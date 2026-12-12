import NativeJointDerivation

/-! Computable equality for intrinsic syntax, used to check inference-rule
conclusions against the exact expected proposition. -/
namespace Concise.NativeJointElaboration
deriving instance DecidableEq for Var
deriving instance DecidableEq for TypedTerm
deriving instance DecidableEq for TypedFormula
end Concise.NativeJointElaboration
