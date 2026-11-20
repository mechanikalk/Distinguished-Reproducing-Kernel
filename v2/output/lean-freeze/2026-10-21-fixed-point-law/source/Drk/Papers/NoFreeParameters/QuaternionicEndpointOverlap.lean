import Drk.Papers.NoFreeParameters.QuaternionicRadialGaugeAudit
import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpoint
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Normalized overlaps of two explicitly calculated quaternion-valued kernels:
the existing compact radial gauge of the tautological kernel and the literal
cubic-diagonal Hardy endpoint expression. Their values, radial responses, and
gauge-invariant discrepancy are derived from these same kernels. This is a
comparison, not an identification of every compact/noncompact reproductive
candidate with either expression. Totalized inverse values outside the open
ball are used only for convenient global algebra and differentiation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicEndpointOverlap

open Quaternion QuaternionicRadialGaugeAudit
open scoped Quaternion

/-- The literal endpoint has its claimed cubic diagonal at every interior
label; the totalized algebraic identity also holds outside that domain. -/
-- Review role: BRIDGE | QuaternionicEndpointOverlap.endpoint_diagonal
theorem endpoint_diagonal (q : ℍ) :
    QuaternionicHardyEndpoint.kernel q q = (((1 - normSq q) ^ 3)⁻¹ : ℝ) := by
  have hp : (1 : ℍ) - star q * q = ((1 - normSq q : ℝ) : ℍ) := by
    rw [Quaternion.star_mul_self]
    norm_cast
  rw [QuaternionicHardyEndpoint.kernel, hp]
  simp only [normSq_coe, star_coe, Quaternion.smul_coe]
  congr 1
  by_cases h : 1 - normSq q = 0
  · simp [h]
  · field_simp

/-- The compact gauge has cubic diagonal, but its normalized overlap still
has degree one. The endpoint's normalized origin overlap has degree three. -/
-- Review role: MAIN | QuaternionicEndpointOverlap.origin_overlaps
theorem origin_overlaps (q : ℍ) :
    normalizedOverlap gaugedKernel 0 q = (1 + normSq q)⁻¹ ∧
    normalizedOverlap QuaternionicHardyEndpoint.kernel 0 q = (1 - normSq q)^3 := by
  constructor
  · rw [overlap_formula]
    simp [radial]
  · simp only [normalizedOverlap, QuaternionicHardyEndpoint.kernel_zero_left,
      map_one, Quaternion.re_one, one_mul, one_div]
    rw [endpoint_diagonal]
    change (((1 - normSq q)^3)⁻¹)⁻¹ = _
    rw [inv_inv]

/-- The first radial derivative is computed from the actual compact overlap. -/
-- Review role: BRIDGE | QuaternionicEndpointOverlap.compact_radial_derivative
theorem compact_radial_derivative (u : ℍ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => normalizedOverlap gaugedKernel 0 (r • u))
      (-2 * t * normSq u / (1 + t^2 * normSq u)^2) t := by
  have hn : 1 + t^2 * normSq u ≠ 0 := by
    have := Quaternion.normSq_nonneg (a := u)
    positivity
  have h := ((((hasDerivAt_id t).pow 2).mul_const (normSq u)).const_add 1).inv hn
  convert h using 1
  · funext r
    rw [(origin_overlaps (r • u)).1, normSq_smul]
    rfl
  · norm_num only [Pi.pow_apply, id_eq, Nat.cast_ofNat, pow_one, Nat.reduceSub, mul_one]
    ring

/-- The first radial derivative is computed from the same endpoint kernel,
not supplied as an independent metric. -/
-- Review role: BRIDGE | QuaternionicEndpointOverlap.endpoint_radial_derivative
theorem endpoint_radial_derivative (u : ℍ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => normalizedOverlap QuaternionicHardyEndpoint.kernel 0 (r • u))
      (-6 * t * normSq u * (1 - t^2 * normSq u)^2) t := by
  have h := ((((hasDerivAt_id t).pow 2).mul_const (normSq u)).const_sub 1).pow 3
  convert h using 1
  · funext r
    rw [(origin_overlaps (r • u)).2, normSq_smul]
    rfl
  · norm_num only [Pi.pow_apply, id_eq, Nat.cast_ofNat, pow_one, Nat.reduceSub, mul_one]
    ring

/-- Both first derivatives vanish at the origin. Their second derivatives
are respectively minus two and minus six times the same squared norm. -/
-- Review role: MAIN | QuaternionicEndpointOverlap.radial_second_derivatives
theorem radial_second_derivatives (u : ℍ) :
    HasDerivAt (fun t : ℝ => deriv
      (fun r : ℝ => normalizedOverlap gaugedKernel 0 (r • u)) t)
      (-2 * normSq u) 0 ∧
    HasDerivAt (fun t : ℝ => deriv
      (fun r : ℝ => normalizedOverlap QuaternionicHardyEndpoint.kernel 0 (r • u)) t)
      (-6 * normSq u) 0 := by
  have hnum := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).mul_const (normSq u)
  have hden := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSq u)).const_add 1).pow 2
  constructor
  · have h := hnum.div hden (by norm_num)
    convert h using 1
    · funext t
      rw [(compact_radial_derivative u t).deriv]
      rfl
    · norm_num
  · have hnum' := ((hasDerivAt_id (0 : ℝ)).const_mul (-6)).mul_const (normSq u)
    have hden' := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSq u)).const_sub 1).pow 2
    have h := hnum'.mul hden'
    convert h using 1
    · funext t
      rw [(endpoint_radial_derivative u t).deriv]
      rfl
    · norm_num

/-- Every nonzero interior probe separates these actual normalized overlaps. -/
-- Review role: MAIN | QuaternionicEndpointOverlap.origin_overlap_strict
theorem origin_overlap_strict (q : ℍ) (hq : q ≠ 0) (hball : normSq q < 1) :
    normalizedOverlap QuaternionicHardyEndpoint.kernel 0 q <
      normalizedOverlap gaugedKernel 0 q := by
  rw [(origin_overlaps q).1, (origin_overlaps q).2]
  have hR : 0 < normSq q := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hq))
  have hden : 0 < 1 + normSq q := by positivity
  rw [inv_eq_one_div, lt_div_iff₀ hden]
  have hs : 0 < 1 - normSq q ^ 2 := by nlinarith
  have hp : 0 < normSq q * (2 * (1 - normSq q ^ 2) + normSq q ^ 3) := by positivity
  nlinarith [show 1 - (1 - normSq q)^3 * (1 + normSq q) =
    normSq q * (2 * (1 - normSq q^2) + normSq q^3) by ring]

/-- No nonvanishing real gauge on either kernel can repair that mismatch. -/
-- Review role: MAIN | QuaternionicEndpointOverlap.real_gauges_preserve_mismatch
theorem real_gauges_preserve_mismatch (q : ℍ) (hq : q ≠ 0) (hball : normSq q < 1)
    (a b : ℍ → ℝ) (ha0 : a 0 ≠ 0) (haq : a q ≠ 0)
    (hb0 : b 0 ≠ 0) (hbq : b q ≠ 0) :
    normalizedOverlap (fun x y => (b x * b y) • QuaternionicHardyEndpoint.kernel x y) 0 q <
      normalizedOverlap (fun x y => (a x * a y) • gaugedKernel x y) 0 q := by
  rw [overlap_real_gauge _ b 0 q hb0 hbq, overlap_real_gauge _ a 0 q ha0 haq]
  exact origin_overlap_strict q hq hball

end Drk.FPL.QuaternionicEndpointOverlap
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
