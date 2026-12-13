import PrimeCompactKernel
import PrimeCurveModes
import Mathlib.Tactic.FieldSimp

/-!
# The compact response on the quadratic chart

Probe the affine chart [1 : z : z²] at [1 : 1 : 1]. On the unit circle
the reciprocal cubic response K satisfies conj(K(z)) = z⁶ K(z).
On roots of unity of order dividing nR, coprimality with 6 excludes
both the poles and the ambiguity of taking sixth roots.
-/

noncomputable section

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.PrimeChart
open scoped ComplexConjugate

/-- The chart map is injective before any restriction on z. -/
theorem quadraticChart_injective : Function.Injective (fun z : ℂ => point (z, z^2)) := by
  intro z w he
  change point (z, z^2) = point (w, w^2) at he
  rw [point, point, Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨c, hc⟩ := he
  have h1 := congrArg Prod.fst hc
  change c * 1 = 1 at h1
  rw [mul_one] at h1
  rw [h1, one_smul] at hc
  exact congrArg (fun a : Homogeneous => a.2.1) hc.symm

/-- The manuscript's compact kernel evaluated at a fixed quadratic-chart probe. -/
def quadraticResponse (z : ℂ) : ℂ :=
  normalizedCompactKernel (z, z^2) (1, 1)

theorem quadraticResponse_eq (z : ℂ) :
    quadraticResponse z = ((1 + z + z^2)^3)⁻¹ := by
  simp only [quadraticResponse, normalizedCompactKernel, star_one, mul_one, add_assoc]

private theorem root_nonzero {z : ℂ} (hz : z^nR = 1) : z ≠ 0 := by
  intro he
  rw [he, zero_pow (by decide : nR ≠ 0)] at hz
  exact zero_ne_one hz

private theorem root_six {z : ℂ} (hz : z^nR = 1) (h6 : z^6 = 1) : z = 1 := by
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one h6)
  rw [show nR.gcd 6 = 1 by decide] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- A pole would give a nontrivial cube root of unity. -/
theorem quadraticResponse_den_ne_zero {z : ℂ} (hz : z^nR = 1) :
    1 + z + z^2 ≠ 0 := by
  intro h
  have h3 : z^3 = 1 := by linear_combination (z-1)*h
  have he := root_six hz (by rw [show 6 = 3*2 by decide, pow_mul, h3, one_pow])
  rw [he] at h
  norm_num at h

theorem quadraticResponse_ne_zero {z : ℂ} (hz : z^nR = 1) :
    quadraticResponse z ≠ 0 := by
  rw [quadraticResponse_eq]
  exact inv_ne_zero (pow_ne_zero 3 (quadraticResponse_den_ne_zero hz))

/-- Inverting a unit phase conjugates the entire response. -/
theorem quadraticResponse_inv {z : ℂ} (hz : ‖z‖ = 1) :
    quadraticResponse z⁻¹ = conj (quadraticResponse z) := by
  rw [quadraticResponse_eq, quadraticResponse_eq, map_inv₀, map_pow, map_add,
    map_add, map_one, map_pow, Complex.inv_eq_conj hz]

/-- Phase survives the reciprocal cube through the sixth power. -/
theorem quadraticResponse_phase {z : ℂ} (hz : ‖z‖ = 1) :
    conj (quadraticResponse z) = z^6 * quadraticResponse z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have he : 1 + z⁻¹ + (z⁻¹)^2 = (1 + z + z^2) / z^2 := by
    field_simp
    ring
  rw [← quadraticResponse_inv hz, quadraticResponse_eq, quadraticResponse_eq, he,
    div_pow, inv_div, ← pow_mul, div_eq_mul_inv]

/-- The full complex response separates all nR-th roots of unity. -/
theorem quadraticResponse_inj {z w : ℂ} (hz : z^nR = 1) (hw : w^nR = 1) :
    quadraticResponse z = quadraticResponse w ↔ z = w := by
  refine ⟨fun h => ?_, congrArg quadraticResponse⟩
  have h6 : z^6 = w^6 := by
    have he := congrArg (starRingEnd ℂ) h
    rw [quadraticResponse_phase (Complex.norm_eq_one_of_pow_eq_one hz (by decide)),
      quadraticResponse_phase (Complex.norm_eq_one_of_pow_eq_one hw (by decide)), h] at he
    exact mul_right_cancel₀ (quadraticResponse_ne_zero hw) he
  apply (div_eq_one_iff_eq (root_nonzero hw)).mp
  apply root_six
  · rw [div_pow, hz, hw, div_one]
  · rw [div_pow, h6, div_self (pow_ne_zero _ (root_nonzero hw))]

/-- Inverse phases on the unit circle have equal response magnitude. -/
theorem quadraticResponse_inv_norm {z : ℂ} (hz : ‖z‖ = 1) :
    ‖quadraticResponse z⁻¹‖ = ‖quadraticResponse z‖ := by
  rw [quadraticResponse_inv hz, Complex.norm_conj]

/-- Every nonidentity nR-th root gives a distinct response of equal magnitude. -/
theorem quadraticResponse_inverse_pair {z : ℂ} (hz : z^nR = 1) (hne : z ≠ 1) :
    (z⁻¹)^nR = 1 ∧ quadraticResponse z⁻¹ ≠ quadraticResponse z ∧
      ‖quadraticResponse z⁻¹‖ = ‖quadraticResponse z‖ := by
  have hi : (z⁻¹)^nR = 1 := by rw [inv_pow, hz, inv_one]
  refine ⟨hi, ?_, quadraticResponse_inv_norm
    (Complex.norm_eq_one_of_pow_eq_one hz (by decide))⟩
  intro he
  have heq := (quadraticResponse_inj hi hz).mp he
  have h2 := inv_mul_cancel₀ (root_nonzero hz)
  rw [heq, ← sq] at h2
  exact hne (root_six hz (by rw [show 6 = 2*3 by decide, pow_mul, h2, one_pow]))

/-- The kernel as defined on the original compact chart is nonzero and lossless. -/
theorem quadratic_kernel_lossless {z w : ℂ} (hz : z^nR = 1) (hw : w^nR = 1) :
    normalizedCompactKernel (z, z^2) (1, 1) ≠ 0 ∧
    (normalizedCompactKernel (z, z^2) (1, 1) =
      normalizedCompactKernel (w, w^2) (1, 1) ↔ z = w) :=
  ⟨quadraticResponse_ne_zero hz, quadraticResponse_inj hz hw⟩

#print axioms quadraticChart_injective
#print axioms quadratic_kernel_lossless
#print axioms quadraticResponse_den_ne_zero
#print axioms quadraticResponse_ne_zero
#print axioms quadraticResponse_phase
#print axioms quadraticResponse_inj
#print axioms quadraticResponse_inverse_pair

end CompactDualSpectrum.Plane
