import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
The literal cubic-diagonal endpoint expression on the FULL eight-real-
dimensional Fano carrier. Its norm is explicitly Euclidean, not the default
product/Pi norm. The proofs use real bilinearity, conjugation, and the signed
coordinate permutations obtained by multiplication by each unit axis. No
associativity or associative group of octonions is assumed.

This is a test of the specified coefficient kernel. It neither constructs its
reproducing measure nor identifies every octonionic reproductive candidate
with this expression. Subsequent finite-section integration can test that
same kernel without assuming a derivative-integral interchange.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicCubicEndpoint

open OctonionicBoundaryObstruction Filter
open scoped Topology BigOperators

-- Review role: SUPPORT | OctonionicCubicEndpoint.one
def one : Horizontal := (1, 0)

-- Review role: SUPPORT | OctonionicCubicEndpoint.normSq
def normSq (q : Horizontal) : ℝ := q.1 ^ 2 + gram q.2 q.2

-- Review role: SUPPORT | OctonionicCubicEndpoint.coordinate
def coordinate (q : Horizontal) : Fin 8 → ℝ :=
  ![q.1, q.2 0, q.2 1, q.2 2, q.2 3, q.2 4, q.2 5, q.2 6]

-- Review role: SUPPORT | OctonionicCubicEndpoint.axis
def axis : Fin 8 → Horizontal := ![one,
  (0, ![1, 0, 0, 0, 0, 0, 0]), (0, ![0, 1, 0, 0, 0, 0, 0]),
  (0, ![0, 0, 1, 0, 0, 0, 0]), (0, ![0, 0, 0, 1, 0, 0, 0]),
  (0, ![0, 0, 0, 0, 1, 0, 0]), (0, ![0, 0, 0, 0, 0, 1, 0]),
  (0, ![0, 0, 0, 0, 0, 0, 1])]

-- Review role: SUPPORT | OctonionicCubicEndpoint.marker
def marker (a : Fin 8) (t : ℝ) : Horizontal := t • axis a

-- Review role: SUPPORT | OctonionicCubicEndpoint.kernel
def kernel (p q : Horizontal) : Horizontal :=
  (normSq (one - octMul (octConj q) p) ^ 2)⁻¹ •
    octConj (one - octMul (octConj q) p)

-- Review role: SUPPORT | OctonionicCubicEndpoint.sectionDifference
def sectionDifference (a : Fin 8) (t : ℝ) (q : Horizontal) : Horizontal :=
  t⁻¹ • (kernel q (marker a t) - one)

-- Review role: SUPPORT | OctonionicCubicEndpoint.firstSection
def firstSection (a : Fin 8) (q : Horizontal) : Horizontal :=
  (4 * coordinate q a, 0) - octMul (octConj q) (axis a)

-- Review role: SUPPORT | OctonionicCubicEndpoint.denominator
def denominator (a : Fin 8) (t : ℝ) (q : Horizontal) : ℝ :=
  1 - 2 * t * coordinate q a + t ^ 2 * normSq q

-- Review role: BRIDGE | OctonionicCubicEndpoint.normSq_nonneg
theorem normSq_nonneg (q : Horizontal) : 0 ≤ normSq q := by
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_self_nonneg (q.2 i))

-- Review role: BRIDGE | OctonionicCubicEndpoint.normSq_smul
theorem normSq_smul (t : ℝ) (q : Horizontal) : normSq (t • q) = t ^ 2 * normSq q := by
  simp [normSq, gram, Fin.sum_univ_succ]
  ring

-- Review role: BRIDGE | OctonionicCubicEndpoint.normSq_conj
theorem normSq_conj (q : Horizontal) : normSq (octConj q) = normSq q := by
  simp [normSq, octConj, gram]

-- Review role: SUPPORT | OctonionicCubicEndpoint.normSq_eq_zero
private theorem normSq_eq_zero (q : Horizontal) : normSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hsum : 0 ≤ gram q.2 q.2 :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (q.2 i)
    have hre : q.1 = 0 := by
      dsimp [normSq] at h
      nlinarith [sq_nonneg q.1]
    have hgram : gram q.2 q.2 = 0 := by
      simpa only [normSq, hre, zero_pow (by decide : 2 ≠ 0), zero_add] using h
    have him : q.2 = 0 := by
      funext i
      have hi : (q.2 i) ^ 2 ≤ gram q.2 q.2 := by
        simpa only [pow_two] using
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (q.2 j))
            (Finset.mem_univ i))
      have hz : q.2 i = 0 := by nlinarith [sq_nonneg (q.2 i)]
      exact hz
    exact Prod.ext hre him
  · rintro rfl
    simp [normSq, gram]

-- Review role: SUPPORT | OctonionicCubicEndpoint.radial
private def radial (q : Horizontal) : Horizontal :=
  (normSq q ^ 2)⁻¹ • octConj q

-- Review role: SUPPORT | OctonionicCubicEndpoint.radial_normSq
private theorem radial_normSq (q : Horizontal) :
    normSq (radial q) = (normSq q ^ 3)⁻¹ := by
  rw [radial, normSq_smul, normSq_conj]
  by_cases h : normSq q = 0
  · simp [h]
  · field_simp

-- Review role: SUPPORT | OctonionicCubicEndpoint.radial_injective
private theorem radial_injective : Function.Injective radial := by
  intro a b hab
  have hnorm : normSq a = normSq b := by
    have hn := congrArg normSq hab
    rw [radial_normSq, radial_normSq] at hn
    exact (show Odd 3 by decide).pow_injective (inv_injective hn)
  by_cases hn : normSq a = 0
  · have ha := (normSq_eq_zero a).mp hn
    have hb := (normSq_eq_zero b).mp (hnorm.symm.trans hn)
    exact ha.trans hb.symm
  · have hscale : (normSq a ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hn)
    have hc : octConj a = octConj b := by
      apply smul_right_injective Horizontal hscale
      simpa only [radial, ← hnorm] using hab
    simpa only [octConj_involutive] using congrArg octConj hc

/-- The exact full-valued endpoint kernel determines its ordered product.
The radial inverse-cube decoder is injective, including its totalized zero
case. No real-part projection, metric premise, or associative law is used. -/
-- Review role: MAIN | OctonionicCubicEndpoint.ordered_pair_eq_of_kernel_eq
theorem ordered_pair_eq_of_kernel_eq {p q u v : Horizontal}
    (h : kernel p q = kernel u v) :
    octMul (octConj q) p = octMul (octConj v) u := by
  have hh : OctonionicCubicEndpoint.one - octMul (octConj q) p =
      OctonionicCubicEndpoint.one - octMul (octConj v) u :=
    radial_injective h
  exact sub_right_injective hh


-- Review role: BRIDGE | OctonionicCubicEndpoint.one_mul
theorem one_mul (q : Horizontal) : octMul one q = q := by
  apply Prod.ext
  · simp [one, octMul, gram]
  · funext i
    fin_cases i <;> simp [one, octMul, cross, Matrix.vecHead, Matrix.vecTail]

-- Review role: BRIDGE | OctonionicCubicEndpoint.mul_one
theorem mul_one (q : Horizontal) : octMul q one = q := by
  apply Prod.ext
  · simp [one, octMul, gram]
  · funext i
    fin_cases i <;> simp [one, octMul, cross, Matrix.vecHead, Matrix.vecTail]

-- Review role: MAIN | OctonionicCubicEndpoint.conj_mul_self
theorem conj_mul_self (q : Horizontal) : octMul (octConj q) q = (normSq q, 0) := by
  apply Prod.ext
  · simp [octMul, octConj, normSq, gram, Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;> simp [octMul, octConj, cross] <;> ring

private theorem conj_mul (p q : Horizontal) :
    octConj (octMul p q) = octMul (octConj q) (octConj p) := by
  apply Prod.ext
  · simp [octMul, octConj, gram, Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;> simp [octMul, octConj, cross] <;> ring

private theorem conj_smul (t : ℝ) (q : Horizontal) :
    octConj (t • q) = t • octConj q := by
  apply Prod.ext
  · rfl
  · funext i
    simp [octConj]

private theorem conj_sub (p q : Horizontal) :
    octConj (p - q) = octConj p - octConj q := by
  apply Prod.ext
  · rfl
  · funext i
    simp [octConj]
    ring

private theorem mul_smul (t : ℝ) (p q : Horizontal) :
    octMul p (t • q) = t • octMul p q := by
  apply Prod.ext
  · simp [octMul, gram, Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;> simp [octMul, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem axis_normSq (a : Fin 8) : normSq (axis a) = 1 := by
  fin_cases a <;> norm_num [axis, one, normSq, gram, Fin.sum_univ_succ]

private theorem axis_coordinate (a : Fin 8) (q : Horizontal) :
    (octMul (octConj q) (axis a)).1 = coordinate q a := by
  fin_cases a <;> simp [axis, one, coordinate, octMul, octConj, gram, Fin.sum_univ_succ]

/-- Each unit-axis product is a signed permutation of the eight coordinates. -/
-- Review role: MAIN | OctonionicCubicEndpoint.axis_product_normSq
theorem axis_product_normSq (a : Fin 8) (q : Horizontal) :
    normSq (octMul (octConj q) (axis a)) = normSq q := by
  fin_cases a <;>
    simp [axis, one, normSq, octMul, octConj, gram, cross, Fin.sum_univ_succ,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem scalar_sub_normSq (c : ℝ) (q : Horizontal) :
    normSq ((c, 0) - q) = c ^ 2 - 2 * c * q.1 + normSq q := by
  simp [normSq, gram, Fin.sum_univ_succ]
  ring

-- Review role: BRIDGE | OctonionicCubicEndpoint.marker_normSq
theorem marker_normSq (a : Fin 8) (t : ℝ) : normSq (marker a t) = t ^ 2 := by
  simp only [marker, normSq_smul, axis_normSq, _root_.mul_one]

-- Review role: SUPPORT | OctonionicCubicEndpoint.kernel_zero_left
theorem kernel_zero_left (q : Horizontal) : kernel 0 q = one := by
  simp [kernel, one, normSq, octConj, octMul, gram, cross, Fin.sum_univ_succ]

-- Review role: SUPPORT | OctonionicCubicEndpoint.kernel_zero_right
theorem kernel_zero_right (q : Horizontal) : kernel q 0 = one := by
  simp [kernel, one, normSq, octConj, octMul, gram, cross, Fin.sum_univ_succ]

-- Review role: MAIN | OctonionicCubicEndpoint.kernel_conj
theorem kernel_conj (p q : Horizontal) : octConj (kernel p q) = kernel q p := by
  have h : octConj (one - octMul (octConj q) p) = one - octMul (octConj p) q := by
    rw [conj_sub, conj_mul, octConj_involutive]
    simp [one, octConj]
  have hn : normSq (one - octMul (octConj p) q) =
      normSq (one - octMul (octConj q) p) := by rw [← h, normSq_conj]
  simp only [kernel, conj_smul, octConj_involutive, hn]
  rw [← h, octConj_involutive]

-- Review role: BRIDGE | OctonionicCubicEndpoint.axis_denominator
theorem axis_denominator (a : Fin 8) (t : ℝ) (q : Horizontal) :
    normSq (one - octMul (octConj (marker a t)) q) = denominator a t q := by
  have h : normSq (one - octMul (octConj (marker a t)) q) =
      normSq (one - t • octMul (octConj q) (axis a)) := by
    rw [← normSq_conj (one - octMul (octConj (marker a t)) q), conj_sub,
      conj_mul, octConj_involutive, marker, mul_smul]
    simp [one, octConj]
  rw [h]
  change normSq ((1, 0) - t • octMul (octConj q) (axis a)) = _
  rw [scalar_sub_normSq]
  simp only [denominator, normSq_smul, axis_product_normSq, Prod.smul_fst,
    smul_eq_mul, axis_coordinate]
  ring

-- Review role: BRIDGE | OctonionicCubicEndpoint.kernel_axis
theorem kernel_axis (a : Fin 8) (t : ℝ) (q : Horizontal) :
    kernel q (marker a t) =
      (denominator a t q ^ 2)⁻¹ • (one - t • octMul (octConj q) (axis a)) := by
  rw [kernel, axis_denominator, conj_sub, conj_mul, octConj_involutive,
    marker, mul_smul]
  simp [one, octConj]

-- Review role: MAIN | OctonionicCubicEndpoint.axis_diagonal
theorem axis_diagonal (a : Fin 8) (t : ℝ) (ht : |t| < 1) :
    kernel (marker a t) (marker a t) = (((1 - t ^ 2) ^ 3)⁻¹, 0) := by
  have hn : 1 - t ^ 2 ≠ 0 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp ht
    nlinarith
  rw [kernel, conj_mul_self, marker_normSq]
  apply Prod.ext
  · simp [one, normSq, octConj, gram]
    field_simp
  · funext i
    simp [one, octConj]

-- Review role: MAIN | OctonionicCubicEndpoint.firstSection_normSq
theorem firstSection_normSq (a : Fin 8) (q : Horizontal) :
    normSq (firstSection a q) = normSq q + 8 * coordinate q a ^ 2 := by
  rw [firstSection, scalar_sub_normSq, axis_coordinate, axis_product_normSq]
  ring

-- Review role: MAIN | OctonionicCubicEndpoint.sum_firstSection_normSq
theorem sum_firstSection_normSq (q : Horizontal) :
    ∑ a : Fin 8, normSq (firstSection a q) = 16 * normSq q := by
  simp only [firstSection_normSq]
  simp [coordinate, normSq, gram, Fin.sum_univ_succ]
  ring

-- Review role: SUPPORT | OctonionicCubicEndpoint.differenceNumerator
def differenceNumerator (a : Fin 8) (t : ℝ) (q : Horizontal) : Horizontal :=
  ((2 * coordinate q a - t * normSq q) * (1 + denominator a t q), 0) -
    octMul (octConj q) (axis a)

-- Review role: MAIN | OctonionicCubicEndpoint.sectionDifference_eq
theorem sectionDifference_eq (a : Fin 8) (t : ℝ) (q : Horizontal)
    (ht : t ≠ 0) (hD : denominator a t q ≠ 0) :
    sectionDifference a t q =
      (denominator a t q ^ 2)⁻¹ • differenceNumerator a t q := by
  rw [sectionDifference, kernel_axis]
  apply Prod.ext
  · simp [differenceNumerator, one]
    field_simp
    dsimp [denominator]
    ring
  · funext i
    simp [differenceNumerator, one]
    field_simp

-- Review role: MAIN | OctonionicCubicEndpoint.sectionDifference_normSq
theorem sectionDifference_normSq (a : Fin 8) (t : ℝ) (q : Horizontal)
    (ht : t ≠ 0) (hD : denominator a t q ≠ 0) :
    normSq (sectionDifference a t q) = (denominator a t q ^ 2)⁻¹ ^ 2 *
      (((2 * coordinate q a - t * normSq q) * (1 + denominator a t q)) ^ 2 -
        2 * ((2 * coordinate q a - t * normSq q) * (1 + denominator a t q)) *
          coordinate q a + normSq q) := by
  rw [sectionDifference_eq a t q ht hD, normSq_smul, differenceNumerator,
    scalar_sub_normSq, axis_coordinate, axis_product_normSq]

private theorem differenceNumerator_zero (a : Fin 8) (q : Horizontal) :
    differenceNumerator a 0 q = firstSection a q := by
  have h : (2 * coordinate q a - 0 * normSq q) * (1 + denominator a 0 q) =
      4 * coordinate q a := by simp [denominator]; ring
  exact congrArg (fun r : ℝ => (r, 0) - octMul (octConj q) (axis a)) h

-- Review role: MAIN | OctonionicCubicEndpoint.sectionDifference_tendsto
theorem sectionDifference_tendsto {ι : Type*} {L : Filter ι}
    (a : Fin 8) (q : Horizontal) (t : ι → ℝ) (hzero : Tendsto t L (𝓝 0))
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
    dsimp [denominator, differenceNumerator]
    fun_prop (disch := norm_num)
  have hh := hc.tendsto.comp hzero
  have heq : (fun i => sectionDifference a (t i) q) =ᶠ[L]
      (fun i => (denominator a (t i) q ^ 2)⁻¹ • differenceNumerator a (t i) q) := by
    filter_upwards [hne, hDn] with i hi hdi
    exact sectionDifference_eq a (t i) q hi hdi
  simpa only [show denominator a 0 q = 1 by simp [denominator], one_pow,
    inv_one, one_smul, differenceNumerator_zero] using hh.congr' heq.symm

-- Review role: BRIDGE | OctonionicCubicEndpoint.normSq_continuous
theorem normSq_continuous : Continuous normSq := by
  change Continuous (fun q : Horizontal => q.1 ^ 2 + ∑ i, q.2 i * q.2 i)
  fun_prop

-- Review role: BRIDGE | OctonionicCubicEndpoint.sectionDifference_normSq_tendsto
theorem sectionDifference_normSq_tendsto {ι : Type*} {L : Filter ι}
    (a : Fin 8) (q : Horizontal) (t : ι → ℝ) (hzero : Tendsto t L (𝓝 0))
    (hne : ∀ᶠ i in L, t i ≠ 0) :
    Tendsto (fun i => normSq (sectionDifference a (t i) q)) L
      (𝓝 (normSq (firstSection a q))) :=
  normSq_continuous.continuousAt.tendsto.comp (sectionDifference_tendsto a q t hzero hne)

private theorem coordinate_sq_le (a : Fin 8) (q : Horizontal) :
    coordinate q a ^ 2 ≤ normSq q := by
  have h0 := sq_nonneg q.1
  have h1 := sq_nonneg (q.2 0)
  have h2 := sq_nonneg (q.2 1)
  have h3 := sq_nonneg (q.2 2)
  have h4 := sq_nonneg (q.2 3)
  have h5 := sq_nonneg (q.2 4)
  have h6 := sq_nonneg (q.2 5)
  have h7 := sq_nonneg (q.2 6)
  fin_cases a <;> simp [coordinate, normSq, gram, Fin.sum_univ_succ] <;> nlinarith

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

-- Review role: MAIN | OctonionicCubicEndpoint.denominator_bounds
theorem denominator_bounds (a : Fin 8) (t : ℝ) (q : Horizontal)
    (hq : normSq q ≤ 1) (ht : |t| ≤ 1 / 2) :
    1 / 4 ≤ denominator a t q ∧ denominator a t q ≤ 9 / 4 := by
  have h := real_denominator_bounds (coordinate q a) (normSq q) t
    (normSq_nonneg q) (coordinate_sq_le a q) hq ht
  exact ⟨h.1, h.2.1⟩

/-- A uniform bound for the literal finite differences, sufficient for DCT.
The constant is deliberately loose; the same sections and kernel are retained. -/
-- Review role: MAIN | OctonionicCubicEndpoint.sectionDifference_normSq_le
theorem sectionDifference_normSq_le (a : Fin 8) (t : ℝ) (q : Horizontal)
    (hq : normSq q ≤ 1) (ht : t ≠ 0) (hab : |t| ≤ 1 / 2) :
    normSq (sectionDifference a t q) ≤ 43264 := by
  let D := denominator a t q
  let c := (2 * coordinate q a - t * normSq q) * (1 + D)
  have hR0 : 0 ≤ normSq q := (normSq_nonneg q)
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

end Drk.FPL.OctonionicCubicEndpoint
