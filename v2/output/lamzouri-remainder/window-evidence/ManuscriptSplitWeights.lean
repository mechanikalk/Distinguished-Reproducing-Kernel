import ManuscriptPacketHead
import CompactPrimeTorus

noncomputable section
open Set Finset MeasureTheory CompactDualHeight
namespace CompactDualSpectrum.PrimeTorus

/-- The sum of 2 log(p)/sqrt(p) in a translated logarithmic interval. -/
def splitBand (P : Finset ℕ) (x u r : ℝ) : ℝ :=
  ∑ p ∈ P, if |Real.log ((p:ℝ)/x)-u| ≤ r then 2*Real.log p / Real.sqrt p else 0

/-- Subtract the density main term integrated over
[x exp(u-r),x exp(u+r)]. The factor two accounts for the Gaussian splitting
weight and the density one half of the residue class 1 modulo 4. -/
def splitBandError (P : Finset ℕ) (x u r : ℝ) : ℝ :=
  splitBand P x u r - 2 * Real.sqrt x * (Real.exp ((u+r)/2) - Real.exp ((u-r)/2))

def bandLayerWeight (h : ℝ) : ℝ → ℝ :=
  (Ioc 0 (2*h)).indicator (fun s : ℝ ↦ Real.cosh s / (4*(Real.sinh h)^2))

private theorem headLayer_eq (h v s : ℝ) :
    headLayer h v s = bandLayerWeight h s * (if |v| ≤ 2*h-s then 1 else 0) := by
  by_cases hs : 0 < s
  · by_cases hrad : |v| ≤ 2*h-s
    · have ha : s ≤ 2*h-|v| := by linarith
      have hb : s ≤ 2*h := by linarith [abs_nonneg v]
      simp [headLayer, bandLayerWeight, hs, hrad, ha, hb]
    · have ha : ¬ s ≤ 2*h-|v| := by linarith
      simp [headLayer, hs, hrad, ha]
  · simp [headLayer, bandLayerWeight, hs]

private theorem layer_mul_band (P : Finset ℕ) (h x u s : ℝ) :
    bandLayerWeight h s * splitBand P x u (2*h-s) =
      ∑ p ∈ P, (2*Real.log p / Real.sqrt p) * headLayer h (Real.log ((p:ℝ)/x)-u) s := by
  rw [splitBand, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [headLayer_eq]
  split_ifs <;> ring

private theorem layer_mul_band_integrable (P : Finset ℕ) (h x u : ℝ) :
    Integrable (fun s ↦ bandLayerWeight h s * splitBand P x u (2*h-s)) := by
  simp_rw [layer_mul_band]
  exact integrable_finset_sum _ (fun p _ ↦ (headLayer_integrable _ _).const_mul _)

private theorem split_head_eq_integral (P : Finset ℕ) {h : ℝ} (hh : 0 < h) (x u : ℝ) :
    (∑ p ∈ P, (2*Real.log p / Real.sqrt p) * pairedHead h (Real.log ((p:ℝ)/x)-u)) =
      ∫ s, bandLayerWeight h s * splitBand P x u (2*h-s) := by
  simp_rw [layer_mul_band, pairedHead_eq_integral_layer hh]
  rw [integral_finset_sum _ (fun p _ ↦ (headLayer_integrable _ _).const_mul _)]
  exact sum_congr rfl fun p _ ↦ (integral_const_mul _ _).symm

/-- At physical scale x the density term cancels exactly at every translated
interval and every layer of the manuscript's tilted pair. -/
theorem dyadic_splitBandError (P : Finset ℕ) {x : ℝ} (_hx : 0 < x) (u r : ℝ) :
    2 * splitBandError P x u r - Real.sqrt 2 * splitBandError P (2*x) u r =
      2 * splitBand P x u r - Real.sqrt 2 * splitBand P (2*x) u r := by
  simp only [splitBandError, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  linear_combination (2*Real.sqrt x*(Real.exp ((u+r)/2) - Real.exp ((u-r)/2))) *
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

/-- The exact normalized first-pair contribution is a positive-weight integral
of differences between split-prime interval errors at x and 2x. -/
theorem dyadic_head_eq_integral_splitBandError (P : Finset ℕ) {h x : ℝ}
    (hh : 0 < h) (hx : 0 < x) (u : ℝ) :
    2 * (∑ p ∈ P, (2*Real.log p / Real.sqrt p) * pairedHead h (Real.log ((p:ℝ)/x)-u)) -
      Real.sqrt 2 * (∑ p ∈ P, (2*Real.log p / Real.sqrt p) * pairedHead h (Real.log ((p:ℝ)/(2*x))-u)) =
      ∫ s, bandLayerWeight h s * (2*splitBandError P x u (2*h-s) -
        Real.sqrt 2 * splitBandError P (2*x) u (2*h-s)) := by
  simp_rw [dyadic_splitBandError P hx u]
  rw [split_head_eq_integral P hh x u, split_head_eq_integral P hh (2*x) u]
  have hf := (layer_mul_band_integrable P h x u).const_mul 2
  have hg := (layer_mul_band_integrable P h (2*x) u).const_mul (Real.sqrt 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hf hg]
  apply integral_congr_ae
  filter_upwards with s
  ring

private theorem half_log_ratio {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Real.exp (-Real.log (p/x)/2) = Real.sqrt x / Real.sqrt p := by
  rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log (div_pos hp hx), Real.sqrt_div hp.le,
    inv_div]

/-- Reflection of the manuscript's even logarithmic autocorrelation
preserves a positive term of the dyadic weight. -/
theorem dyadic_reflection_of_even_autocorrelation {W R : ℝ → ℝ}
    (hW : ∀ t, 0 < t → W t = Real.exp (-Real.log t/2)*R (Real.log t))
    (hR : ∀ v, R (-v) = R v) {y : ℝ} (hy : 0 < y) :
    (2*W y - W (y/2)) + (2*W (2/y) - W (1/y))/y = W y := by
  have hrec (t : ℝ) (ht : 0 < t) : W (1/t) = t*W t := by
    rw [hW _ (by positivity), hW t ht, half_log_ratio (by norm_num) ht,
      Real.sqrt_one, div_one, Real.log_div (by norm_num) ht.ne', Real.log_one, zero_sub, hR]
    have he : Real.exp (-Real.log t/2) = 1/Real.sqrt t := by
      simpa only [div_one, Real.sqrt_one] using half_log_ratio ht (by norm_num : (0:ℝ)<1)
    rw [he]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr ht)]
    rw [Real.sq_sqrt ht.le]
    ring
  rw [show 2/y = 1/(y/2) by ring, hrec _ (by positivity), hrec _ hy]
  field_simp
  ring

/-- The putative reflection p/x ↦ 2x/p cannot carry one split prime
to another when the physical scale x is an integer. -/
theorem split_reflection_no_prime_pair {p q : ℕ} (hp : p%4 = 1) (hq : q%4 = 1) (x : ℕ) :
    p*q ≠ 2*x^2 := by
  have hp' : Odd p := Nat.odd_iff.mpr (by omega)
  have hq' : Odd q := Nat.odd_iff.mpr (by omega)
  intro he
  exact (Nat.not_even_iff_odd.mpr (hp'.mul hq')) (he ▸ even_two_mul _)

private theorem shifted_head_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : Measurable u) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Integrable (fun a ↦ pairedHead h (t-u a)) μ := by
  refine (integrable_const (pairedHead h 0)).mono'
    ((pairedHead_continuous hh).measurable.comp (measurable_const.sub hu)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun a ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pairedHead_nonneg hh _)] using pairedHead_le_center hh (t-u a)

private theorem averaged_head_primeSum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : Measurable u) {h : ℝ} (hh : 0 < h)
    {W : ℝ → ℝ} (hW : ∀ y : ℝ, 0 < y → W y =
      Real.exp (-Real.log y/2) * ∫ a, pairedHead h (Real.log y-u a) ∂μ)
    (N : ℕ) {x : ℝ} (hx : 0 < x) : primeSum N W x = Real.sqrt x *
      ∫ a, ∑ p ∈ splitPrimes N, (2*Real.log p / Real.sqrt p) * pairedHead h (Real.log ((p:ℝ)/x)-u a) ∂μ := by
  rw [integral_finset_sum _ (fun p _ ↦ (shifted_head_integrable μ hu hh _).const_mul _), mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.pos
  rw [hW _ (div_pos hp0 hx), half_log_ratio hp0 hx, integral_const_mul]
  ring

/-- After removing its first tilted pair the remaining probability measure
only shifts the center of the prime interval. The completed frequency-one
sum is exactly sqrt(x) times this average of interval errors. -/
theorem dyadic_primeSum_eq_band_error_average {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : Measurable u) {h : ℝ} (hh : 0 < h)
    {W : ℝ → ℝ} (hW : ∀ y : ℝ, 0 < y → W y =
      Real.exp (-Real.log y/2) * ∫ a, pairedHead h (Real.log y-u a) ∂μ)
    (N : ℕ) {x : ℝ} (hx : 0 < x) : 2*primeSum N W x - primeSum N W (2*x) =
      Real.sqrt x * ∫ a, ∫ s, bandLayerWeight h s * (2*splitBandError (splitPrimes N) x (u a) (2*h-s) -
        Real.sqrt 2 * splitBandError (splitPrimes N) (2*x) (u a) (2*h-s)) ∂volume ∂μ := by
  have hint (y : ℝ) : Integrable (fun a ↦ ∑ p ∈ splitPrimes N, (2*Real.log p / Real.sqrt p) *
      pairedHead h (Real.log ((p:ℝ)/y)-u a)) μ :=
    integrable_finset_sum _ (fun p _ ↦ (shifted_head_integrable μ hu hh _).const_mul _)
  simp_rw [← dyadic_head_eq_integral_splitBandError _ hh hx]
  rw [integral_sub ((hint x).const_mul 2) ((hint (2*x)).const_mul (Real.sqrt 2)),
    integral_const_mul, integral_const_mul, averaged_head_primeSum μ hu hh hW N hx,
    averaged_head_primeSum μ hu hh hW N (show 0 < 2*x by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

end CompactDualSpectrum.PrimeTorus

#print axioms CompactDualSpectrum.PrimeTorus.dyadic_splitBandError
#print axioms CompactDualSpectrum.PrimeTorus.dyadic_head_eq_integral_splitBandError
#print axioms CompactDualSpectrum.PrimeTorus.dyadic_primeSum_eq_band_error_average
#print axioms CompactDualSpectrum.PrimeTorus.dyadic_reflection_of_even_autocorrelation
#print axioms CompactDualSpectrum.PrimeTorus.split_reflection_no_prime_pair
