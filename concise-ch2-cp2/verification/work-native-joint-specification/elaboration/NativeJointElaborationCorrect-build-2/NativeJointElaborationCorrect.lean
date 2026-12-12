import NativeJointElaboration

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointElaboration
open NativeJointSyntax

theorem lookup_index (v : Var Γ a) : lookup Γ v.index = some a := by
  induction v with
  | zero => rfl
  | succ v ih => simpa [Var.index, lookup] using ih

theorem infer_erase (t : TypedTerm Γ a) : infer Γ (eraseTerm t) = some a := by
  induction t <;> simp_all [eraseTerm, infer, lookup_index]

theorem wellFormed_erase (p : TypedFormula Γ) : wellFormed Γ (eraseFormula p) = true := by
  induction p <;> simp_all [eraseFormula, wellFormed, infer_erase]

theorem lookupVar_type (Γ : List Ty) (n : Nat) :
    (lookupVar Γ n).map Sigma.fst = lookup Γ n := by
  induction Γ generalizing n with
  | nil => rfl
  | cons a Γ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [lookupVar, lookup]
      cases h : lookupVar Γ n with
      | none => simpa [h] using ih n
      | some v => simpa [h] using ih n

theorem elaborate_type (Γ : List Ty) (t : Term) :
    (elaborate Γ t).map Sigma.fst = infer Γ t := by
  induction t generalizing Γ <;> simp_all [elaborate, infer, expect]

end Concise.NativeJointElaboration
