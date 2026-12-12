import ManuscriptCompactRecurrent

noncomputable section
open CompactDualHeight MeasureTheory Filter Set Finset
open scoped Topology ContDiff

namespace CompactDualSpectrum.FloorIteration

/-- The Chebyshev theta function in the class one modulo four. -/
def splitTheta (t : ℝ) : ℝ :=
  ∑ p ∈ PrimeTorus.splitPrimes ⌊t⌋₊, Real.log p

private abbrev V := manuscriptDyadicWeight
private abbrev band := Set.Icc (1/2 : ℝ) 4

private theorem deriv_supp : Function.support (deriv V) ⊆ band :=
  support_deriv_subset.trans (closure_minimal manuscript_dyadic_derivative_data.2.1 isClosed_Icc)

private theorem deriv_int : Integrable (deriv V) :=
  (manuscript_dyadic_derivative_data.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (compact_of_support_interval deriv_supp)

private def layer (x : ℝ) (p : ℕ) (u : ℝ) :=
  Real.log p * (Set.Ici (p/x)).indicator (deriv V) u

private theorem layer_int (x : ℝ) (p : ℕ) : Integrable (layer x p) :=
  (deriv_int.indicator measurableSet_Ici).const_mul _

private theorem layer_integral (x : ℝ) (p : ℕ) :
    ∫ u, layer x p u = - (Real.log p * V (p/x)) := by
  have h := HasCompactSupport.integral_Ioi_deriv_eq
    (manuscript_dyadic_derivative_data.1.of_le (by simp) : ContDiff ℝ 1 V)
    (compact_of_support_interval manuscript_dyadic_derivative_data.2.1) ((p:ℝ)/x)
  unfold layer
  rw [integral_const_mul, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, h, mul_neg]

private theorem cutoff_filter {x u : ℝ} (hx : 0 < x) (hu : u ∈ band) :
    (PrimeTorus.splitPrimes ⌊4*x⌋₊).filter (fun p : ℕ ↦ (p:ℝ)/x ≤ u) =
      PrimeTorus.splitPrimes ⌊x*u⌋₊ := by
  have hu0 : 0 ≤ x*u := mul_nonneg hx.le (by linarith [hu.1])
  ext p
  simp only [PrimeTorus.splitPrimes, mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,_⟩,hres⟩,hq⟩
    exact ⟨⟨hp,Nat.le_floor (by linarith [(div_le_iff₀ hx).mp hq])⟩,hres⟩
  · rintro ⟨⟨hp,hq⟩,hres⟩
    have hle := (Nat.le_floor_iff hu0).mp hq
    exact ⟨⟨⟨hp,hq.trans (Nat.floor_mono (by nlinarith [mul_le_mul_of_nonneg_left hu.2 hx.le]))⟩,hres⟩,
      (div_le_iff₀ hx).mpr (by linarith)⟩

private theorem sum_layer_eq {x u : ℝ} (hx : 0 < x) (hu : u ∈ band) :
    (∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, layer x p u) = splitTheta (x*u) * deriv V u := by
  rw [splitTheta, ← cutoff_filter hx hu, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : (p:ℝ)/x ≤ u <;> simp [layer, hp]

private theorem theta_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in band, splitTheta (x*u)*deriv V u) =
      - ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, Real.log p * V (p/x) := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun u hu ↦ (sum_layer_eq hx hu).symm)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ ?_)]
  · rw [integral_finset_sum _ (fun p _ ↦ layer_int x p)]
    simp_rw [layer_integral]
    rw [Finset.sum_neg_distrib]
  · apply Finset.sum_eq_zero
    intro p _
    have h := Function.notMem_support.mp fun ht ↦ hu (deriv_supp ht)
    by_cases hp : (p:ℝ)/x ≤ u <;> simp [layer,hp,h]

private theorem zero_moment : (∫ u in band, u * deriv V u) = 0 := by
  have hs := (Function.support_mul_subset_right id (deriv V)).trans deriv_supp
  have he (s : Set ℝ) (h : band ⊆ s) : (∫ u in s, u*deriv V u) = ∫ u, u*deriv V u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦
      Function.notMem_support.mp (fun ht ↦ hu (h (hs ht))))
  rw [he _ Subset.rfl, ← he (Ioi 0) (fun u hu ↦ by simpa only [Set.mem_Ioi] using
    (show 0 < u by linarith [hu.1]))]
  exact manuscript_dyadic_derivative_data.2.2

/-- Exact partial summation for the manuscript's signed dyadic weight. -/
theorem manuscript_signed_eq_theta_discrepancy {x : ℝ} (hx : 0 < x) :
    splitDifference manuscriptWindow x =
      -2 * ∫ u in Set.Icc (1/2 : ℝ) 4, (splitTheta (x*u) - x*u/2) * deriv manuscriptDyadicWeight u := by
  have hs : IntegrableOn (fun u ↦ splitTheta (x*u)*deriv V u) band :=
    ((integrable_finset_sum _ (fun p (_ : p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊) ↦ layer_int x p)).integrableOn).congr
      ((ae_restrict_mem measurableSet_Icc).mono (fun u hu ↦ sum_layer_eq hx hu))
  have hc : Continuous (fun u : ℝ ↦ u*deriv V u) :=
    continuous_id.mul (manuscript_dyadic_derivative_data.1.continuous_deriv (by simp))
  have he (u : ℝ) : (splitTheta (x*u)-x*u/2)*deriv V u =
      splitTheta (x*u)*deriv V u - (x/2)*(u*deriv V u) := by ring
  simp_rw [he]
  rw [integral_sub hs (hc.integrableOn_Icc.const_mul _),integral_const_mul,zero_moment,
    mul_zero,sub_zero,theta_integral hx,manuscript_split_sum,neg_mul_neg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- A bound for the ordinary split-theta discrepancy on this physical shell
controls the signed sum by twice the total variation of its fixed weight. -/
theorem manuscript_signed_le_local_theta {x E : ℝ} (hx : 0 < x)
    (hE : ∀ t ∈ Set.Icc (x/2) (4*x), |splitTheta t - t/2| ≤ E) :
    |splitDifference manuscriptWindow x| ≤
      2*E*(∫ u in Set.Icc (1/2 : ℝ) 4, |deriv manuscriptDyadicWeight u|) := by
  rw [manuscript_signed_eq_theta_discrepancy hx,abs_mul]
  norm_num
  rw [mul_assoc, ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ ↦ abs_nonneg _))
    (deriv_int.abs.integrableOn.const_mul E)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hy : x*u ∈ Set.Icc (x/2) (4*x) := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu.1 hx.le,mul_le_mul_of_nonneg_left hu.2 hx.le]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hE _ hy) (abs_nonneg _)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_eq_theta_discrepancy
#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_le_local_theta
