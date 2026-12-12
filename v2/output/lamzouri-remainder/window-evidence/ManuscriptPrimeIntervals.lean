import ManuscriptSmoothWindow
import ManuscriptSplitWeights
import FloorSplitPrimes

noncomputable section
open Set Finset MeasureTheory CompactDualHeight
namespace CompactDualSpectrum.FloorIteration

/-- One copy of the full logarithmic packet and the tail of the other copy
determine the centers of the intervals left by the first tilted pair. -/
def manuscriptCenterMeasure : Measure (ℝ × ℝ) :=
  (volume.withDensity (fun t ↦ ENNReal.ofReal (manuscriptPacket t))).prod (packetTailLaw 1)

private theorem packet_integrable : Integrable manuscriptPacket :=
  manuscriptPacket_continuous.integrable_of_hasCompactSupport
    (compact_of_support_interval manuscriptPacket_support)

instance : IsFiniteMeasure manuscriptCenterMeasure := by
  unfold manuscriptCenterMeasure
  letI := isFiniteMeasure_withDensity_ofReal packet_integrable.hasFiniteIntegral
  infer_instance

private theorem manuscriptWindow_eq_head_average (y : ℝ) (hy : 0 < y) :
    manuscriptWindow y = Real.exp (-Real.log y/2) *
      ∫ a, pairedHead (boxWidth 0) (Real.log y-(a.1-a.2)) ∂manuscriptCenterMeasure := by
  let h := boxWidth 0
  have hh : 0 < h := by norm_num [h, boxWidth]
  let ν := volume.withDensity fun t ↦ ENNReal.ofReal (manuscriptPacket t)
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal packet_integrable.hasFiniteIntegral
  have hc : Continuous (fun a : ℝ × ℝ ↦ pairedHead h (Real.log y-(a.1-a.2))) :=
    (pairedHead_continuous hh).comp (by fun_prop)
  have hi : Integrable (fun a : ℝ × ℝ ↦ pairedHead h (Real.log y-(a.1-a.2))) (ν.prod (packetTailLaw 1)) := by
    refine (integrable_const (pairedHead h 0)).mono' hc.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun a ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (pairedHead_nonneg hh _)] using
        pairedHead_le_center hh (Real.log y-(a.1-a.2))
  simp only [manuscriptWindow, logPacketWindow, if_pos hy]
  congr 1
  change (∫ t : ℝ, manuscriptPacket t * manuscriptPacket (t-Real.log y)) =
    ∫ a : ℝ × ℝ, pairedHead h (Real.log y-(a.1-a.2)) ∂ν.prod (packetTailLaw 1)
  rw [integral_prod _ hi, show ν = volume.withDensity (fun t ↦ ENNReal.ofReal (manuscriptPacket t)) by rfl,
    integral_withDensity_eq_integral_toReal_smul (μ := volume)
      (f := fun t : ℝ ↦ ENNReal.ofReal (manuscriptPacket t))
      (ENNReal.measurable_ofReal.comp manuscriptPacket_continuous.measurable)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (manuscriptPacket_nonneg t), smul_eq_mul]
  congr 1
  change (∫ s, pairedHead h (t-Real.log y-s) ∂packetTailLaw 1) = _
  apply integral_congr_ae
  filter_upwards with s
  rw [show t-Real.log y-s = -(Real.log y-(t-s)) by ring, pairedHead_even hh]

/-- At every positive scale, with the actual cutoff and the original packet,
the signed split sum is precisely sqrt(x) times a fixed-kernel average of sharp
interval errors for ordinary primes congruent to one modulo four. -/
theorem manuscript_split_eq_prime_intervals {x : ℝ} (hx : 0 < x) :
    splitDifference manuscriptWindow x = Real.sqrt x * ∫ a, ∫ s,
      PrimeTorus.bandLayerWeight (boxWidth 0) s *
        (2*PrimeTorus.splitBandError (PrimeTorus.splitPrimes ⌊4*x⌋₊) x (a.1-a.2) (2*boxWidth 0-s) -
        Real.sqrt 2 * PrimeTorus.splitBandError (PrimeTorus.splitPrimes ⌊4*x⌋₊)
          (2*x) (a.1-a.2) (2*boxWidth 0-s)) ∂volume ∂manuscriptCenterMeasure :=
  PrimeTorus.dyadic_primeSum_eq_band_error_average manuscriptCenterMeasure
    (measurable_fst.sub measurable_snd) (by norm_num [boxWidth]) manuscriptWindow_eq_head_average _ hx

theorem manuscriptAutocorrelation_even (v : ℝ) : manuscriptAutocorrelation (-v) = manuscriptAutocorrelation v := by
  change (∫ t : ℝ, manuscriptPacket t * manuscriptPacket (t - -v)) = _
  rw [show (fun t : ℝ ↦ manuscriptPacket t * manuscriptPacket (t - -v)) =
      (fun t : ℝ ↦ manuscriptPacket (t+v)*manuscriptPacket ((t+v)-v)) by
    funext t; simp [mul_comm]]
  exact integral_add_right_eq_self (fun t : ℝ ↦ manuscriptPacket t * manuscriptPacket (t-v)) v

/-- The two reciprocal samples have a residual of one copy of W, even for
the actual autocorrelation. -/
theorem manuscript_dyadic_reflection {y : ℝ} (hy : 0 < y) :
    (2*manuscriptWindow y - manuscriptWindow (y/2)) +
      (2*manuscriptWindow (2/y) - manuscriptWindow (1/y))/y = manuscriptWindow y :=
  PrimeTorus.dyadic_reflection_of_even_autocorrelation (R := manuscriptAutocorrelation)
    (fun t ht ↦ by simp [manuscriptWindow, logPacketWindow, ht]) manuscriptAutocorrelation_even hy

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_eq_prime_intervals
#print axioms CompactDualSpectrum.FloorIteration.manuscript_dyadic_reflection
