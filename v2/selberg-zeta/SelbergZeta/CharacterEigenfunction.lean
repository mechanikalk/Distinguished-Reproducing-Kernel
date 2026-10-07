import SelbergZeta.InvariantOperator
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-! The algebraic character-eigenfunction argument from Selberg (1956), pp. 55-56.
This concerns linear operators on functions; analytic domains and existence of
the simply transitive subgroup in a particular geometry are separate issues. -/

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X]

theorem character_eigenfunction (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x)
    (T : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (hT : IsInvariantOperator (G := G) T)
    (χ : G →* ℂ) (f : X → ℂ) (hf : ∀ (g : G) x, f (g • x) = χ g * f x)
    (ho : f o = 1) (x : X) : T f x = T f o * f x := by
  obtain ⟨g, hg⟩ := htrans x
  have hfun : (fun y ↦ f (g • y)) = χ g • f := by
    funext y
    exact hf g y
  rw [← hg, ← hT g f o, hfun, map_smul, hf g o, ho, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

end SelbergZeta
