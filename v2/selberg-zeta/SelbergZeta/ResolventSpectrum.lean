import SelbergZeta.EnergyResolvent

/-! Eigenspaces of the unbounded resolvent construction, including finite
multiplicity. The domain condition is part of the eigenspace definition. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Module.End LinearMap

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def partialEigenspace (A : E →ₗ.[ℂ] E) (z : ℂ) : Submodule ℂ E :=
  (LinearMap.ker (A.toFun - z • A.domain.subtype)).map A.domain.subtype

theorem mem_partialEigenspace (A : E →ₗ.[ℂ] E) (z : ℂ) (x : E) :
    x ∈ partialEigenspace A z ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = z • x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.property, ?_⟩
    change A u - z • (u : E) = 0 at hu
    exact sub_eq_zero.mp hu
  · rintro ⟨hx, he⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change A ⟨x, hx⟩ - z • x = 0
    exact sub_eq_zero.mpr he

/-- The eigenvalue equation for the unbounded operator is equivalent to the
corresponding bounded resolvent equation, with domain membership derived. -/
theorem resolventOperator_eigenspace (R : E →L[ℂ] E) (hR : Function.Injective R)
    (a : ℝ) (z : ℂ) (hz : z + (a : ℂ) ≠ 0) :
    partialEigenspace (resolventOperator R hR a) z =
      eigenspace R.toLinearMap (z + (a : ℂ))⁻¹ := by
  ext x
  rw [mem_partialEigenspace, mem_eigenspace_iff]
  constructor
  · rintro ⟨hx, he⟩
    have hi := resolventOperator_right_inverse R hR a ⟨x, hx⟩
    rw [he, ← add_smul, map_smul] at hi
    have ht := congrArg (fun y : E ↦ (z + (a : ℂ))⁻¹ • y) hi
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using ht
  · intro he
    have hr : R ((z + (a : ℂ)) • x) = x := by
      rw [map_smul, show R x = (z + (a : ℂ))⁻¹ • x from he,
        smul_smul, mul_inv_cancel₀ hz, one_smul]
    refine ⟨⟨(z + (a : ℂ)) • x, hr⟩, ?_⟩
    rw [resolventOperator_apply_of_eq R hR a x _ hr, add_smul, add_sub_cancel_right]

/-- Every finite eigenvalue of a compact-resolvent operator has finite
multiplicity, away from the shift where the inverse parameter is undefined. -/
theorem resolventOperator_finite_eigenspace [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : Function.Injective R) (hc : IsCompactOperator R)
    (a : ℝ) (z : ℂ) (hz : z + (a : ℂ) ≠ 0) :
    FiniteDimensional ℂ (partialEigenspace (resolventOperator R hR a) z) := by
  rw [resolventOperator_eigenspace R hR a z hz]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hc _ (inv_ne_zero hz)

/-- The exceptional shift is not an eigenvalue at all. -/
theorem resolventOperator_shift_eigenspace (R : E →L[ℂ] E)
    (hR : Function.Injective R) (a : ℝ) :
    partialEigenspace (resolventOperator R hR a) (-(a : ℂ)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨hd, he⟩ := (mem_partialEigenspace _ _ _).mp hx
  have hi := resolventOperator_right_inverse R hR a ⟨x, hd⟩
  rw [he, neg_smul, neg_add_cancel, map_zero] at hi
  exact hi.symm

theorem resolventOperator_all_eigenspaces_finite [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : Function.Injective R) (hc : IsCompactOperator R)
    (a : ℝ) (z : ℂ) :
    FiniteDimensional ℂ (partialEigenspace (resolventOperator R hR a) z) := by
  by_cases hz : z + (a : ℂ) = 0
  · have he : z = -(a : ℂ) := eq_neg_of_add_eq_zero_left hz
    rw [he, resolventOperator_shift_eigenspace]
    infer_instance
  · exact resolventOperator_finite_eigenspace R hR hc a z hz

/-- Finite multiplicity for the variational operator is derived solely from
the compact energy inclusion. -/
theorem energyOperator_finite_eigenspace [CompleteSpace E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (j : V →L[ℂ] E) (hd : DenseRange j) (hc : IsCompactOperator j)
    (a : ℝ) (z : ℂ) : FiniteDimensional ℂ (partialEigenspace (energyOperator j hd a) z) :=
  resolventOperator_all_eigenspaces_finite _ _ (energyResolvent_compact j hc) a z

end SelbergZeta
