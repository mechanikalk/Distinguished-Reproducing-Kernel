import Drk.Papers.NoFreeParameters.QuaternionicGeneratorContraction
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
Literal algebra and finite differences of the degree-one quaternionic Szego
expression displayed in arXiv:2512.10018v2, Section 7.2. Extending that boundary
formula to two interior arguments is an explicitly specified endpoint model;
no theorem here asserts that it is an interior reproducing kernel. The order
`1 - star q * p` is retained throughout. These calculations do not identify
an arbitrary reproductive candidate or exclude boundary-supported sampling.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicHardyEndpoint

open Quaternion Filter
open QuaternionicBoundaryObstruction (mul_real_smul real_smul_mul)
open scoped Topology BigOperators


-- Review role: SUPPORT | QuaternionicHardyEndpoint.kernel
def kernel (p q : ℍ) : ℍ :=
  (normSq (1 - star q * p) ^ 2)⁻¹ • star (1 - star q * p)

-- Review role: SUPPORT | QuaternionicHardyEndpoint.axis
def axis (a : Fin 4) : ℍ := QuaternionicGeneratorContraction.basisVector a

-- Review role: SUPPORT | QuaternionicHardyEndpoint.marker
def marker (a : Fin 4) (t : ℝ) : ℍ := t • axis a

-- Review role: SUPPORT | QuaternionicHardyEndpoint.coordinate
def coordinate (q : ℍ) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

-- Review role: SUPPORT | QuaternionicHardyEndpoint.sectionDifference
def sectionDifference (a : Fin 4) (t : ℝ) (q : ℍ) : ℍ :=
  t⁻¹ • (kernel q (marker a t) - 1)

-- Review role: SUPPORT | QuaternionicHardyEndpoint.firstSection
def firstSection (a : Fin 4) (q : ℍ) : ℍ :=
  ((4 * coordinate q a : ℝ) : ℍ) - star q * axis a

-- Review role: SUPPORT | QuaternionicHardyEndpoint.denominator
def denominator (a : Fin 4) (t : ℝ) (q : ℍ) : ℝ :=
  1 - 2 * t * coordinate q a + t ^ 2 * normSq q

private theorem axis_normSq (a : Fin 4) : normSq (axis a) = 1 := by
  fin_cases a <;> norm_num [axis, QuaternionicGeneratorContraction.basisVector,
    QuaternionicGeneratorContraction.iUnit, QuaternionicGeneratorContraction.jUnit,
    QuaternionicGeneratorContraction.kUnit, normSq_def']

-- Review role: BRIDGE | QuaternionicHardyEndpoint.marker_normSq
theorem marker_normSq (a : Fin 4) (t : ℝ) : normSq (marker a t) = t ^ 2 := by
  simp only [marker, normSq_smul, axis_normSq, mul_one]

private theorem axis_coordinate (a : Fin 4) (q : ℍ) :
    (star q * axis a).re = coordinate q a := by
  fin_cases a <;> simp [axis, coordinate, QuaternionicGeneratorContraction.basisVector,
    QuaternionicGeneratorContraction.iUnit, QuaternionicGeneratorContraction.jUnit,
    QuaternionicGeneratorContraction.kUnit]

private theorem scalar_sub_normSq (c : ℝ) (q : ℍ) :
    normSq ((c : ℍ) - q) = c ^ 2 - 2 * c * q.re + normSq q := by
  simp [normSq_def']
  ring

-- Review role: SUPPORT | QuaternionicHardyEndpoint.kernel_zero_left
theorem kernel_zero_left (q : ℍ) : kernel 0 q = 1 := by simp [kernel]

-- Review role: SUPPORT | QuaternionicHardyEndpoint.kernel_zero_right
theorem kernel_zero_right (q : ℍ) : kernel q 0 = 1 := by simp [kernel]

-- Review role: MAIN | QuaternionicHardyEndpoint.kernel_star
theorem kernel_star (p q : ℍ) : star (kernel p q) = kernel q p := by
  have h : star (1 - star q * p) = 1 - star p * q := by simp
  have hn : normSq (1 - star p * q) = normSq (1 - star q * p) := by
    rw [← h, normSq_star]
  simp only [kernel, Quaternion.star_smul, star_star, hn]
  simp

-- Review role: BRIDGE | QuaternionicHardyEndpoint.axis_denominator
theorem axis_denominator (a : Fin 4) (t : ℝ) (q : ℍ) :
    normSq (1 - star (marker a t) * q) = denominator a t q := by
  have h : normSq (1 - star (marker a t) * q) =
      normSq (1 - t • (star q * axis a)) := by
    rw [← normSq_star (1 - star (marker a t) * q)]
    simp [marker]
  rw [h]
  change normSq (((1 : ℝ) : ℍ) - t • (star q * axis a)) = _
  rw [scalar_sub_normSq]
  simp only [denominator, normSq_smul, map_mul, normSq_star, axis_normSq, mul_one,
    Quaternion.re_smul, smul_eq_mul, axis_coordinate]
  ring

-- Review role: BRIDGE | QuaternionicHardyEndpoint.kernel_axis
theorem kernel_axis (a : Fin 4) (t : ℝ) (q : ℍ) :
    kernel q (marker a t) =
      (denominator a t q ^ 2)⁻¹ • (1 - t • (star q * axis a)) := by
  rw [kernel, axis_denominator]
  simp [marker]

-- Review role: MAIN | QuaternionicHardyEndpoint.axis_diagonal
theorem axis_diagonal (a : Fin 4) (t : ℝ) (ht : |t| < 1) :
    kernel (marker a t) (marker a t) = (((1 - t ^ 2) ^ 3)⁻¹ : ℝ) := by
  have hn : 1 - t ^ 2 ≠ 0 := by
    have := abs_lt.mp ht
    nlinarith
  have hp : (1 : ℍ) - star (marker a t) * marker a t = ((1 - t ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.star_mul_self]
    simp only [marker, normSq_smul, axis_normSq, mul_one]
    norm_cast
  rw [kernel, hp]
  simp only [normSq_coe, star_coe, Quaternion.smul_coe]
  congr 1
  field_simp

-- Review role: MAIN | QuaternionicHardyEndpoint.firstSection_normSq
theorem firstSection_normSq (a : Fin 4) (q : ℍ) :
    normSq (firstSection a q) = normSq q + 8 * coordinate q a ^ 2 := by
  rw [firstSection, scalar_sub_normSq]
  simp only [map_mul, normSq_star, axis_normSq, mul_one, axis_coordinate]
  ring

-- Review role: MAIN | QuaternionicHardyEndpoint.sum_firstSection_normSq
theorem sum_firstSection_normSq (q : ℍ) :
    ∑ a : Fin 4, normSq (firstSection a q) = 12 * normSq q := by
  simp only [firstSection_normSq, Fin.sum_univ_four]
  simp [coordinate, normSq_def']
  ring

-- Review role: SUPPORT | QuaternionicHardyEndpoint.differenceNumerator
def differenceNumerator (a : Fin 4) (t : ℝ) (q : ℍ) : ℍ :=
  (((2 * coordinate q a - t * normSq q) * (1 + denominator a t q) : ℝ) : ℍ) -
    star q * axis a

/-- This identity cancels the finite difference of two ACTUAL sections. -/
-- Review role: MAIN | QuaternionicHardyEndpoint.sectionDifference_eq
theorem sectionDifference_eq (a : Fin 4) (t : ℝ) (q : ℍ)
    (ht : t ≠ 0) (hD : denominator a t q ≠ 0) :
    sectionDifference a t q =
      (denominator a t q ^ 2)⁻¹ • differenceNumerator a t q := by
  rw [sectionDifference, kernel_axis]
  apply Quaternion.ext <;> simp [differenceNumerator] <;>
    field_simp <;> (try dsimp [denominator]) <;> ring

/-- Exact real norm identity, with no assumed first-jet norm. -/
-- Review role: MAIN | QuaternionicHardyEndpoint.sectionDifference_normSq
theorem sectionDifference_normSq (a : Fin 4) (t : ℝ) (q : ℍ)
    (ht : t ≠ 0) (hD : denominator a t q ≠ 0) :
    normSq (sectionDifference a t q) = (denominator a t q ^ 2)⁻¹ ^ 2 *
      (((2 * coordinate q a - t * normSq q) * (1 + denominator a t q)) ^ 2 -
        2 * ((2 * coordinate q a - t * normSq q) * (1 + denominator a t q)) *
          coordinate q a + normSq q) := by
  rw [sectionDifference_eq a t q ht hD, normSq_smul, differenceNumerator,
    scalar_sub_normSq]
  simp only [axis_coordinate, map_mul, normSq_star, axis_normSq, mul_one]

private theorem differenceNumerator_zero (a : Fin 4) (q : ℍ) :
    differenceNumerator a 0 q = firstSection a q := by
  have h : (2 * coordinate q a - 0 * normSq q) * (1 + denominator a 0 q) =
      4 * coordinate q a := by simp [denominator]; ring
  exact congrArg (fun r : ℝ => (r : ℍ) - star q * axis a) h

/-- Pointwise limit of the actual finite expansions; no integral or
unspecified presentation is differentiated. -/
-- Review role: MAIN | QuaternionicHardyEndpoint.sectionDifference_tendsto
theorem sectionDifference_tendsto {ι : Type*} {L : Filter ι}
    (a : Fin 4) (q : ℍ) (t : ι → ℝ) (hzero : Tendsto t L (𝓝 0))
    (hne : ∀ᶠ i in L, t i ≠ 0) :
    Tendsto (fun i => sectionDifference a (t i) q) L (𝓝 (firstSection a q)) := by
  have hDc : Continuous (fun u : ℝ => denominator a u q) := by
    dsimp [denominator]
    fun_prop
  have hD : Tendsto (fun i => denominator a (t i) q) L (𝓝 1) := by
    simpa only [denominator, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, add_zero] using hDc.continuousAt.tendsto.comp hzero
  have hDn : ∀ᶠ i in L, denominator a (t i) q ≠ 0 :=
    hD.eventually (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))
  have hc : ContinuousAt
      (fun u : ℝ => (denominator a u q ^ 2)⁻¹ • differenceNumerator a u q) 0 := by
    have hN : Continuous (fun u : ℝ => differenceNumerator a u q) := by
      unfold differenceNumerator
      apply Continuous.sub
      · apply Quaternion.continuous_coe.comp
        dsimp [denominator]
        fun_prop
      · exact continuous_const
    have hDen : ContinuousAt (fun u : ℝ => (denominator a u q ^ 2)⁻¹) 0 := by
      dsimp [denominator]
      fun_prop (disch := norm_num)
    exact hDen.smul hN.continuousAt
  have hh := hc.tendsto.comp hzero
  have heq : (fun i => sectionDifference a (t i) q) =ᶠ[L]
      (fun i => (denominator a (t i) q ^ 2)⁻¹ • differenceNumerator a (t i) q) := by
    filter_upwards [hne, hDn] with i hi hdi
    exact sectionDifference_eq a (t i) q hi hdi
  simpa only [show denominator a 0 q = 1 by simp [denominator], one_pow,
    inv_one, one_smul, differenceNumerator_zero] using hh.congr' heq.symm

-- Review role: BRIDGE | QuaternionicHardyEndpoint.sectionDifference_normSq_tendsto
theorem sectionDifference_normSq_tendsto {ι : Type*} {L : Filter ι}
    (a : Fin 4) (q : ℍ) (t : ι → ℝ) (hzero : Tendsto t L (𝓝 0))
    (hne : ∀ᶠ i in L, t i ≠ 0) :
    Tendsto (fun i => normSq (sectionDifference a (t i) q)) L
      (𝓝 (normSq (firstSection a q))) := by
  exact Quaternion.continuous_normSq.continuousAt.tendsto.comp
    (sectionDifference_tendsto a q t hzero hne)

private theorem coordinate_sq_le (a : Fin 4) (q : ℍ) :
    coordinate q a ^ 2 ≤ normSq q := by
  fin_cases a <;> simp [coordinate, normSq_def'] <;>
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

private theorem real_denominator_bounds (x R t : ℝ) (hR0 : 0 ≤ R)
    (hx : x ^ 2 ≤ R) (hR : R ≤ 1) (ht : |t| ≤ 1 / 2) :
    1 / 4 ≤ 1 - 2 * t * x + t ^ 2 * R ∧
    1 - 2 * t * x + t ^ 2 * R ≤ 9 / 4 ∧
    |(2 * x - t * R) * (1 + (1 - 2 * t * x + t ^ 2 * R))| ≤ 12 := by
  have hxabs : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have htx : |t * x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |t| * |x| ≤ (1 / 2) * 1 :=
      mul_le_mul ht hxabs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    obtain ⟨htl, htu⟩ := abs_le.mp ht
    nlinarith
  have hp : 0 ≤ t ^ 2 * (R - x ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)
  have hhalf : 0 ≤ 1 / 2 - t * x := by
    have := le_abs_self (t * x)
    linarith
  have hlo : 1 / 4 ≤ 1 - 2 * t * x + t ^ 2 * R := by
    nlinarith [sq_nonneg (1 / 2 - t * x)]
  have hhi : 1 - 2 * t * x + t ^ 2 * R ≤ 9 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hR (sq_nonneg t)
    have htxlo := neg_abs_le (t * x)
    nlinarith
  refine ⟨hlo, hhi, ?_⟩
  have htr : |t * R| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hR0]
    calc |t| * R ≤ (1 / 2) * 1 :=
      mul_le_mul ht hR hR0 (by norm_num)
      _ = _ := by ring
  have h2x : |2 * x| ≤ 2 := by
    rw [abs_mul]
    norm_num
    linarith
  have hc : |2 * x - t * R| ≤ 3 := by
    have := abs_sub (2 * x) (t * R)
    linarith
  have hd : |1 + (1 - 2 * t * x + t ^ 2 * R)| ≤ 4 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [abs_mul]
  exact (mul_le_mul hc hd (abs_nonneg _) (by norm_num)).trans (by norm_num)

-- Review role: MAIN | QuaternionicHardyEndpoint.denominator_bounds
theorem denominator_bounds (a : Fin 4) (t : ℝ) (q : ℍ)
    (hq : normSq q ≤ 1) (ht : |t| ≤ 1 / 2) :
    1 / 4 ≤ denominator a t q ∧ denominator a t q ≤ 9 / 4 := by
  have h := real_denominator_bounds (coordinate q a) (normSq q) t
    Quaternion.normSq_nonneg (coordinate_sq_le a q) hq ht
  exact ⟨h.1, h.2.1⟩

/-- A uniform bound for the literal finite differences, sufficient for DCT.
The constant is deliberately loose; the same sections and kernel are retained. -/
-- Review role: MAIN | QuaternionicHardyEndpoint.sectionDifference_normSq_le
theorem sectionDifference_normSq_le (a : Fin 4) (t : ℝ) (q : ℍ)
    (hq : normSq q ≤ 1) (ht : t ≠ 0) (hab : |t| ≤ 1 / 2) :
    normSq (sectionDifference a t q) ≤ 43264 := by
  let D := denominator a t q
  let c := (2 * coordinate q a - t * normSq q) * (1 + D)
  have hR0 : 0 ≤ normSq q := Quaternion.normSq_nonneg
  have hx := coordinate_sq_le a q
  have h := real_denominator_bounds (coordinate q a) (normSq q) t hR0 hx hq hab
  have hD : (1 / 4 : ℝ) ≤ D := h.1
  have hc : |c| ≤ 12 := h.2.2
  have hxabs : |coordinate q a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcx : |c * coordinate q a| ≤ 12 := by
    rw [abs_mul]
    exact (mul_le_mul hc hxabs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc2 : c ^ 2 ≤ 144 := by
    obtain ⟨hcl, hcu⟩ := abs_le.mp hc
    nlinarith
  have hnum : c ^ 2 - 2 * c * coordinate q a + normSq q ≤ 169 := by
    have := neg_abs_le (c * coordinate q a)
    nlinarith
  have hnum0 : 0 ≤ c ^ 2 - 2 * c * coordinate q a + normSq q := by
    nlinarith [sq_nonneg (c - coordinate q a)]
  have hDn : D ≠ 0 := by linarith
  have hDsq : (1 / 16 : ℝ) ≤ D ^ 2 := by nlinarith
  have hi : (D ^ 2)⁻¹ ≤ 16 := by
    apply (inv_le_comm₀ (by positivity : 0 < D ^ 2) (by norm_num)).mpr
    norm_num
    exact hDsq
  have hi0 : 0 ≤ (D ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hi2 : ((D ^ 2)⁻¹) ^ 2 ≤ 256 := by nlinarith
  rw [sectionDifference_normSq a t q ht hDn]
  change ((D ^ 2)⁻¹) ^ 2 * (c ^ 2 - 2 * c * coordinate q a + normSq q) ≤ _
  calc
    _ ≤ 256 * 169 := mul_le_mul hi2 hnum hnum0 (by norm_num)
    _ = 43264 := by norm_num

end Drk.FPL.QuaternionicHardyEndpoint
