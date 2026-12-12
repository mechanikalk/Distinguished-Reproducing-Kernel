import Concise.NativeEqualityProblemCore
import Concise.NativeEqualitySemantics
import Concise.NativeUniquePairSemantics

/-! Uniform meaning of a complete conditional equality problem. Universals
range over complex scalars; its foundational interpretation remains external. -/
noncomputable section
namespace Concise.NativeEqualityProblemSemantics
open NativeGeometrySemantics NativeIdealSemantics NativeEqualityProblemCore
open NativeUniquePairSemantics

def evalMatrix (p : Problem) (ρ : Nat → ℂ) : Prop :=
  ContextHolds ρ p.guards ∧ EqHolds ρ p.premises → evalTerm ρ p.left = evalTerm ρ p.right

def evalProblem (p : Problem) (ρ : Nat → ℂ) : Prop :=
  allParameters p.parameters (evalMatrix p) ρ

def HoldsProblem (p : Problem) : Prop := ∀ ρ, evalProblem p ρ

theorem check_matrix_sound (proof : NativeEqualityCore.Proof) (p : Problem)
    (h : NativeEqualityProblemCore.check proof p = true) (ρ : Nat → ℂ) : evalMatrix p ρ := by
  rintro ⟨hg, he⟩
  exact NativeEqualitySemantics.check_sound ρ p.guards p.premises proof p.left p.right hg he h

theorem check_sound (proof : NativeEqualityCore.Proof) (p : Problem)
    (h : NativeEqualityProblemCore.check proof p = true) : HoldsProblem p :=
  allParameters_of_forall p.parameters (evalMatrix p) (check_matrix_sound proof p h)

end Concise.NativeEqualityProblemSemantics
