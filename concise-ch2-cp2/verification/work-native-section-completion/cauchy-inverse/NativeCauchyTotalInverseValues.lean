import NativeCauchyInverseSequences

/-! Total inverse representatives. Null-equivalent sequences use the constant
zero sequence; every other Cauchy representative uses its pointwise inverse.
This explicit classical branch is proved compatible with equivalence. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyTotalInverseValues
open NativeGaussianRational (Scalar)
open NativeCauchyScalars NativeCauchyInverseSequences

noncomputable def values (f : Seq) : Seq := by
  classical
  exact if Equivalent f (constant 0) then constant 0 else inverseValues f

theorem values_of_zero {f : Seq} (h : Equivalent f (constant 0)) : values f = constant 0 := by
  classical
  simp only [values,if_pos h]

theorem values_of_nonzero {f : Seq} (h : ¬ Equivalent f (constant 0)) : values f = inverseValues f := by
  classical
  simp only [values,if_neg h]

theorem values_cauchy {f : Seq} (hf : Cauchy f) : Cauchy (values f) := by
  classical
  by_cases hz : Equivalent f (constant 0)
  · rw [values_of_zero hz]
    exact constant_cauchy 0
  · rw [values_of_nonzero hz]
    exact inverse_cauchy hf hz

theorem zero_equivalent_iff {f g : Seq} (hfg : Equivalent f g) :
    Equivalent f (constant 0) ↔ Equivalent g (constant 0) :=
  ⟨fun h => equivalent_trans (equivalent_symm hfg) h, fun h => equivalent_trans hfg h⟩

theorem values_equivalent {f g : Seq} (hf : Cauchy f) (hg : Cauchy g) (hfg : Equivalent f g) :
    Equivalent (values f) (values g) := by
  classical
  have hz := zero_equivalent_iff hfg
  by_cases hzf : Equivalent f (constant 0)
  · rw [values_of_zero hzf,values_of_zero (hz.mp hzf)]
    exact equivalent_refl _
  · have hzg : ¬ Equivalent g (constant 0) := fun h => hzf (hz.mpr h)
    rw [values_of_nonzero hzf,values_of_nonzero hzg]
    exact inverse_equivalent hf hg hzf hzg hfg

theorem values_zero : values (constant 0) = constant 0 :=
  values_of_zero (equivalent_refl _)

theorem values_constant (a : Scalar) : values (constant a) = constant a⁻¹ := by
  classical
  by_cases ha : a=0
  · subst a
    rw [values_zero]
    rw [show (0 : Scalar)⁻¹=0 from NativeGaussianRational.inv_zero]
  · have hz : ¬ Equivalent (constant a) (constant 0) := fun h => ha ((constant_equivalent_iff a 0).mp h)
    rw [values_of_nonzero hz]
    rfl

theorem values_mul_equivalent_one {f : Seq} (hf : Cauchy f) (hn : ¬ Equivalent f (constant 0)) :
    Equivalent (fun n => values f n*f n) (constant 1) := by
  rw [values_of_nonzero hn]
  exact inverse_mul_equivalent_one hf hn

theorem mul_values_equivalent_one {f : Seq} (hf : Cauchy f) (hn : ¬ Equivalent f (constant 0)) :
    Equivalent (fun n => f n*values f n) (constant 1) := by
  rw [values_of_nonzero hn]
  exact mul_inverse_equivalent_one hf hn

end Concise.NativeCauchyTotalInverseValues
