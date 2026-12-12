import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Projective multiplication on the compact dual. The complex determinant of the
derivative at [1:0:0] is the action on the anticanonical fiber there. -/

noncomputable section

namespace CompactDualSpectrum.PrimeChart

abbrev Tangent := ℂ × ℂ
abbrev Homogeneous := ℂ × Tangent

def multiplyFirst (q : ℂ) : Homogeneous →ₗ[ℂ] Homogeneous where
  toFun v := (q * v.1, v.2)
  map_add' _ _ := Prod.ext (mul_add ..) rfl
  map_smul' c v := Prod.ext (by change q * (c * v.1) = c * (q * v.1); ring) rfl

theorem multiplyFirst_injective {q : ℂ} (hq : q ≠ 0) : Function.Injective (multiplyFirst q) := by
  intro v w h
  have h₁ := congrArg (fun z : Homogeneous ↦ z.1) h
  have h₂ := congrArg (fun z : Homogeneous ↦ z.2) h
  exact Prod.ext (mul_left_cancel₀ hq h₁) h₂

/-- The normalized representative of a point in the first affine chart. -/
def point (u : Tangent) : Projectivization ℂ Homogeneous :=
  Projectivization.mk ℂ (1, u) (by simp)

/-- The local action on the two complex tangent directions. -/
def scale (q : ℂ) : Tangent →L[ℂ] Tangent :=
  q⁻¹ • ContinuousLinearMap.id ℂ Tangent

theorem map_point {q : ℂ} (hq : q ≠ 0) (u : Tangent) :
    Projectivization.map (multiplyFirst q) (multiplyFirst_injective hq) (point u) =
      point (scale q u) := by
  rw [point, Projectivization.map_mk, point, Projectivization.mk_eq_mk_iff']
  refine ⟨q, Prod.ext ?_ ?_⟩
  · change q * 1 = q * 1
    rfl
  · change q • (q⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul]

theorem scale_iterate (q : ℂ) (m : ℕ) (u : Tangent) :
    (scale q)^[m] u = scale (q^m) u := by
  induction m generalizing u with
  | zero => simp [scale]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change (q ^ m)⁻¹ • (q⁻¹ • u) = (q ^ (m+1))⁻¹ • u
    rw [smul_smul, pow_succ, mul_inv, mul_comm]

theorem chart_determinant (q : ℂ) (u : Tangent) :
    LinearMap.det ((fderiv ℂ (scale q) u : Tangent →L[ℂ] Tangent) : Tangent →ₗ[ℂ] Tangent)
      = (q⁻¹)^2 := by
  rw [(scale q).fderiv]
  change LinearMap.det (q⁻¹ • (LinearMap.id : Tangent →ₗ[ℂ] Tangent)) = _
  simp [Module.finrank_prod, Module.finrank_self]

/-- The determinant norm does not depend on the choice of the Gaussian unit
in a generator, and it multiplies with the prime norm under iteration. -/
theorem iterated_jacobian_norm (q : ℂ) (m : ℕ) (u : Tangent) :
    ‖LinearMap.det ((fderiv ℂ (scale (q^m)) u : Tangent →L[ℂ] Tangent) : Tangent →ₗ[ℂ] Tangent)‖
      = ((Complex.normSq q)⁻¹)^m := by
  rw [chart_determinant, norm_pow, norm_inv, norm_pow, ← Complex.sq_norm]
  group

/-- The logarithmic scale associated with 1+i by the compact determinant line is log 2. -/
theorem ramified_prime_energy (u : Tangent) :
    -Real.log ‖LinearMap.det ((fderiv ℂ (scale (1+Complex.I)) u :
      Tangent →L[ℂ] Tangent) : Tangent →ₗ[ℂ] Tangent)‖ = Real.log 2 := by
  have h := iterated_jacobian_norm (1+Complex.I) 1 u
  have hn : Complex.normSq (1+Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  rw [pow_one, pow_one, hn] at h
  rw [h, Real.log_inv, neg_neg]

end CompactDualSpectrum.PrimeChart

#print axioms CompactDualSpectrum.PrimeChart.map_point
#print axioms CompactDualSpectrum.PrimeChart.scale_iterate
#print axioms CompactDualSpectrum.PrimeChart.chart_determinant
#print axioms CompactDualSpectrum.PrimeChart.iterated_jacobian_norm
#print axioms CompactDualSpectrum.PrimeChart.ramified_prime_energy
