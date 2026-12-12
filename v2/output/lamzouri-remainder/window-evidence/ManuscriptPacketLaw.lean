import ManuscriptRawBox
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ENNReal
namespace CompactDualHeight

private theorem box_pos (i : ℕ) : 0 < boxWidth i := by unfold boxWidth; positivity

private def boxLaw (i : ℕ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (rawBox (boxWidth i) t))

private instance (i : ℕ) : IsProbabilityMeasure (boxLaw i) := by
  constructor
  rw [boxLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (rawBox_integrable _) (ae_of_all _ (rawBox_nonneg (box_pos i).le)),
    rawBox_integral (box_pos i), ENNReal.ofReal_one]

private theorem boxLaw_ae (i : ℕ) : ∀ᵐ t ∂boxLaw i, t ∈ Icc (-boxWidth i) (boxWidth i) := by
  rw [boxLaw, ae_withDensity_iff ((rawBox_measurable _).ennreal_ofReal)]
  filter_upwards with t ht
  by_contra h
  simp [rawBox,h] at ht

private def clip (h t : ℝ) : ℝ := max (-h) (min h t)

private theorem clip_bound {h : ℝ} (hh : 0 ≤ h) (t : ℝ) : |clip h t| ≤ h :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem boxLaw_laplace (i : ℕ) (z : ℂ) (hz : 1+z ≠ 0) :
    (∫ t : ℝ, Complex.exp (z*(clip (boxWidth i) t : ℂ)) ∂boxLaw i) = tilted (boxWidth i) (1+z) := by
  calc
    _ = ∫ t : ℝ, Complex.exp (z*(t : ℂ)) ∂boxLaw i := by
      apply integral_congr_ae
      filter_upwards [boxLaw_ae i] with t ht
      rw [clip, min_eq_right ht.2, max_eq_right ht.1]
    _ = _ := by
      rw [boxLaw, integral_withDensity_eq_integral_toReal_smul
        ((rawBox_measurable _).ennreal_ofReal) (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
      convert rawBox_laplace (box_pos i) z hz using 1
      congr 1
      ext t
      rw [ENNReal.toReal_ofReal (rawBox_nonneg (box_pos i).le t)]
      exact Complex.real_smul.trans (mul_comm _ _)

private def boxPairLaw (i : ℕ) := (boxLaw i).prod (boxLaw i)
private instance (i : ℕ) : IsProbabilityMeasure (boxPairLaw i) := by unfold boxPairLaw; infer_instance

private def increment (i : ℕ) (u : ℝ × ℝ) : ℝ :=
  clip (boxWidth i) u.1 - clip (boxWidth i) u.2

@[fun_prop] private theorem continuous_increment (i : ℕ) : Continuous (increment i) := by
  unfold increment clip
  fun_prop

private theorem increment_bound (i : ℕ) (u : ℝ × ℝ) : |increment i u| ≤ 2 * boxWidth i := by
  exact (abs_sub _ _).trans (by linarith [clip_bound (box_pos i).le u.1, clip_bound (box_pos i).le u.2])

private theorem pair_laplace (i : ℕ) (z : ℂ) (hz : |z.re| ≤ 1/2) :
    (∫ u, Complex.exp (z*(increment i u : ℂ)) ∂boxPairLaw i) = pairedBox i z := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hz
  have hp : 1+z ≠ 0 := by intro he; apply_fun Complex.re at he; simp at he; linarith
  have hm : 1+(-z) ≠ 0 := by intro he; apply_fun Complex.re at he; simp at he; linarith
  have heq (u : ℝ × ℝ) : Complex.exp (z*(increment i u : ℂ)) =
      Complex.exp (z*(clip (boxWidth i) u.1 : ℂ)) * Complex.exp ((-z)*(clip (boxWidth i) u.2 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp [increment]; ring
  simp_rw [heq]
  calc
    _ = (∫ t : ℝ, Complex.exp (z*(clip (boxWidth i) t : ℂ)) ∂boxLaw i) *
        ∫ t : ℝ, Complex.exp ((-z)*(clip (boxWidth i) t : ℂ)) ∂boxLaw i :=
      integral_prod_mul _ _
    _ = _ := by rw [boxLaw_laplace i z hp, boxLaw_laplace i (-z) hm]; rfl

abbrev PacketSample := ℕ → ℝ × ℝ

def packetIncrement (k i : ℕ) (u : PacketSample) : ℝ := increment (k+i) (u i)

theorem continuous_packetIncrement (k i : ℕ) : Continuous (packetIncrement k i) :=
  (continuous_increment _).comp (continuous_apply i)

theorem measurable_packetIncrement (k i : ℕ) : Measurable (packetIncrement k i) :=
  (continuous_packetIncrement k i).measurable

def packetPathLaw (k : ℕ) : Measure PacketSample := Measure.infinitePi (fun i ↦ boxPairLaw (k+i))
instance (k : ℕ) : IsProbabilityMeasure (packetPathLaw k) := by unfold packetPathLaw; infer_instance

private theorem width_majorant (k : ℕ) : HasSum (fun i : ℕ ↦ 2*boxWidth (k+i)) (4*boxWidth k) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (2*boxWidth k) using 1
  · ext i
    rw [boxWidth, show k+i+4 = k+4+i by omega, pow_add, one_div_pow]
    unfold boxWidth
    ring
  · ring

private theorem summable_increment (k : ℕ) (u : PacketSample) :
    Summable fun i : ℕ ↦ increment (k+i) (u i) :=
  (width_majorant k).summable.of_norm_bounded (fun i ↦ increment_bound (k+i) _)

def packetTailSum (k : ℕ) (u : PacketSample) : ℝ := ∑' i, increment (k+i) (u i)

theorem continuous_packetTailSum (k : ℕ) : Continuous (packetTailSum k) :=
  continuous_tsum (fun i ↦ continuous_packetIncrement k i) (width_majorant k).summable
    (fun i u ↦ increment_bound (k+i) (u i))

theorem measurable_packetTailSum (k : ℕ) : Measurable (packetTailSum k) :=
  (continuous_packetTailSum k).measurable

private theorem partial_bound (k : ℕ) (s : Finset ℕ) (u : PacketSample) :
    |∑ i ∈ s, increment (k+i) (u i)| ≤ 4*boxWidth k := by
  calc
    _ ≤ ∑ i ∈ s, |increment (k+i) (u i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ s, 2*boxWidth (k+i) := sum_le_sum (fun i _ ↦ increment_bound _ _)
    _ ≤ _ := sum_le_hasSum s (fun i _ ↦ mul_nonneg (by norm_num) (box_pos (k+i)).le) (width_majorant k)

theorem packetPartialSum_bound (k n : ℕ) (u : PacketSample) :
    |∑ i ∈ range n, packetIncrement k i u| ≤ 4*boxWidth k := partial_bound k (range n) u

/-- Removing the first n paired boxes leaves the deterministic radius of
the remaining geometric tail, for every sample path. -/
theorem packetTailSum_error (k n : ℕ) (u : PacketSample) :
    |packetTailSum k u - ∑ i ∈ range n, packetIncrement k i u| ≤ 4*boxWidth (k+n) := by
  let v : PacketSample := fun j ↦ u (j+n)
  have heq : packetTailSum k u - ∑ i ∈ range n, packetIncrement k i u =
      packetTailSum (k+n) v := by
    rw [packetTailSum, ← (summable_increment k u).sum_add_tsum_nat_add n]
    unfold packetIncrement
    rw [add_sub_cancel_left]
    unfold packetTailSum
    congr 1
    ext j
    simp only [v]
    rw [show k+(j+n) = k+n+j by omega]
  rw [heq]
  exact le_of_tendsto ((summable_increment (k+n) v).hasSum.tendsto_sum_nat.abs)
    (Eventually.of_forall (fun m ↦ partial_bound (k+n) (range m) v))

/-- Probability law of the log-coordinate sum of the independent paired boxes
from index k on, with the manuscript's first half-width equal to 1/16. -/
def packetTailLaw (k : ℕ) : Measure ℝ := (packetPathLaw k).map (packetTailSum k)

instance (k : ℕ) : IsProbabilityMeasure (packetTailLaw k) :=
  Measure.isProbabilityMeasure_map (measurable_packetTailSum k).aemeasurable

theorem packetTailLaw_bound (k : ℕ) : ∀ᵐ t ∂packetTailLaw k, |t| ≤ 4 * boxWidth k := by
  apply (ae_map_iff (measurable_packetTailSum k).aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
  apply ae_of_all
  intro u
  exact le_of_tendsto ((summable_increment k u).hasSum.tendsto_sum_nat.abs)
    (Eventually.of_forall (fun n ↦ partial_bound k (range n) u))

private theorem finite_laplace (k : ℕ) (s : Finset ℕ) (z : ℂ) (hz : |z.re| ≤ 1/2) :
    (∫ u : PacketSample, Complex.exp (z * ((∑ i ∈ s, increment (k+i) (u i) : ℝ) : ℂ)) ∂packetPathLaw k) =
      ∏ i ∈ s, pairedBox (k+i) z := by
  let F := fun (i : ℕ) (u : ℝ × ℝ) ↦ Complex.exp (z*(increment (k+i) u : ℂ))
  let G := fun (u : s → ℝ × ℝ) ↦ ∏ i : s, F i (u i)
  have hG : Continuous G := by
    dsimp only [G,F]
    fun_prop (disch := exact continuous_increment _)
  have h := integral_restrict_infinitePi (fun i : ℕ ↦ boxPairLaw (k+i)) hG.aestronglyMeasurable
  have eq1 (u : PacketSample) : Complex.exp (z * ((∑ i ∈ s, increment (k+i) (u i) : ℝ) : ℂ)) =
      G (s.restrict u) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact (s.prod_attach (fun i ↦ F i (u i))).symm
  simp_rw [eq1]
  change (∫ u : PacketSample, G (s.restrict u) ∂Measure.infinitePi _) = _
  rw [h]
  change (∫ u : s → ℝ × ℝ, ∏ i : s, F i (u i) ∂Measure.pi _) = _
  calc
    _ = ∏ i : s, ∫ u, F i u ∂boxPairLaw (k+i) := integral_fintype_prod_eq_prod _
    _ = _ := by
      simp only [F, pair_laplace _ _ hz]
      exact s.prod_attach (fun i ↦ pairedBox (k+i) z)

/-- The actual log-coordinate infinite convolution has the product of the
normalized tilted-box factors as its Laplace transform in the arithmetic strip. -/
theorem packetTailLaw_hasProd (k : ℕ) (z : ℂ) (hz : |z.re| ≤ 1/2) :
    HasProd (fun i : ℕ ↦ pairedBox (k+i) z)
      (∫ t : ℝ, Complex.exp (z*(t : ℂ)) ∂packetTailLaw k) := by
  rw [packetTailLaw, integral_map (measurable_packetTailSum k).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (z*(t : ℂ))) _)]
  let F := fun (s : Finset ℕ) (u : PacketSample) ↦ Complex.exp (z * ((∑ i ∈ s, increment (k+i) (u i) : ℝ) : ℂ))
  change Tendsto (fun s : Finset ℕ ↦ ∏ i ∈ s, pairedBox (k+i) z) atTop _
  simp_rw [← finite_laplace k _ z hz]
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ ↦ Real.exp (|z.re| * (4*boxWidth k)))
  · apply Eventually.of_forall
    intro s
    dsimp only [F]
    apply Continuous.aestronglyMeasurable
    fun_prop
  · refine Eventually.of_forall fun s ↦ ae_of_all _ fun u ↦ ?_
    dsimp only [F]
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (partial_bound k s u) (abs_nonneg _)))
  · exact integrable_const _
  · apply ae_of_all
    intro u
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (summable_increment k u).hasSum))

theorem multipliable_tail_pairedBox (k : ℕ) (z : ℂ) (hz : |z.re| ≤ 1/2) :
    Multipliable (fun i : ℕ ↦ pairedBox (k+i) z) := (packetTailLaw_hasProd k z hz).multipliable

theorem packetTailLaw_laplace (k : ℕ) (z : ℂ) (hz : |z.re| ≤ 1/2) :
    (∫ t : ℝ, Complex.exp (z*(t : ℂ)) ∂packetTailLaw k) = ∏' i : ℕ, pairedBox (k+i) z :=
  (packetTailLaw_hasProd k z hz).tprod_eq.symm

theorem packetLaw_laplace (z : ℂ) (hz : |z.re| ≤ 1/2) :
    (∫ t : ℝ, Complex.exp (z*(t : ℂ)) ∂packetTailLaw 0) = boxResponse z := by
  simpa only [Nat.zero_add, boxResponse] using packetTailLaw_laplace 0 z hz

end CompactDualHeight
#print axioms CompactDualHeight.packetTailLaw_bound
#print axioms CompactDualHeight.packetTailLaw_hasProd
#print axioms CompactDualHeight.packetLaw_laplace
