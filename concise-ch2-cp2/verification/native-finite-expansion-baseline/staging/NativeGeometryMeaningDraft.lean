import Concise.NativeGeometryCore
import Mathlib.Data.Complex.Basic

/-! Recursive meaning of the full native scalar syntax. Every binder ranges
over all complex scalars; nonzero guards are interpreted as propositions. -/
noncomputable section
namespace Concise.NativeGeometrySemantics
open NativeGeometryCore

def evalTerm (ρ : Nat → ℂ) : Term → ℂ
  | .var i => ρ i
  | .zero => 0
  | .one => 1
  | .neg a => -evalTerm ρ a
  | .add a b => evalTerm ρ a + evalTerm ρ b
  | .mul a b => evalTerm ρ a * evalTerm ρ b
  | .inv a => (evalTerm ρ a)⁻¹
  | .conj a => star (evalTerm ρ a)

def evalFormula (ρ : Nat → ℂ) : Formula → Prop
  | .eq a b => evalTerm ρ a = evalTerm ρ b
  | .nonzero a => evalTerm ρ a ≠ 0
  | .conj a b => evalFormula ρ a ∧ evalFormula ρ b
  | .imp a b => evalFormula ρ a → evalFormula ρ b
  | .all i f => ∀ c : ℂ, evalFormula (Function.update ρ i c) f

def Holds (f : Formula) : Prop := ∀ ρ : Nat → ℂ, evalFormula ρ f

def ContextHolds (ρ : Nat → ℂ) (Γ : Context) : Prop :=
  ∀ a ∈ Γ, evalTerm ρ a ≠ 0

end Concise.NativeGeometrySemantics
