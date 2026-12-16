import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicEvaluation

/-!
The full quaternion-valued norm-cubic pairing on compact projective frames,
including the missing affine point.  `frame (some q) = (1,q)` and
`frame none = (0,1)` cover HP¹ in chosen value frames.  No quotient topology
or global bundle classification is needed for the finite calculation.

Four actual labels prove that no positive scalar sampling measure reproduces
this SAME kernel.  Arbitrary nonnegative sampling weights are allowed, so a
nonzero real change of frame, including unit normalization, cannot repair it.
This is a specified-kernel obstruction, not a classification of all compact
quaternionic kernels or of the full reproductive datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCompactNormCubic
open Quaternion MeasureTheory

abbrev Label := Option ℍ

-- Review role: SUPPORT | QuaternionicCompactNormCubic.frame
def frame : Label → Fin 2 → ℍ
  | some q => ![1,q]
  | none => ![0,1]

-- Review role: SUPPORT | QuaternionicCompactNormCubic.framePair
def framePair (u v : Fin 2 → ℍ) : ℍ := ∑ i, u i * star (v i)

-- Review role: SUPPORT | QuaternionicCompactNormCubic.frameKernel
def frameKernel (u v : Fin 2 → ℍ) : ℍ :=
  normSq (framePair u v) • framePair u v

-- Review role: SUPPORT | QuaternionicCompactNormCubic.kernel
def kernel (p q : Label) : ℍ := frameKernel (frame p) (frame q)

/-- The affine part is the same full quaternionic positive evaluation kernel. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.affine_kernel
theorem affine_kernel (p q : ℍ) :
    kernel (some p) (some q) = QuaternionicWeightedCubicAudit.kernel p q := by
  simp [kernel, frameKernel, framePair, frame, Fin.sum_univ_two,
    QuaternionicWeightedCubicAudit.kernel]

-- Review role: MAIN | QuaternionicCompactNormCubic.infinity_column
theorem infinity_column (p : ℍ) : kernel (some p) none = normSq p • p := by
  simp [kernel, frameKernel, framePair, frame, Fin.sum_univ_two]

-- Review role: MAIN | QuaternionicCompactNormCubic.infinity_row
theorem infinity_row (q : ℍ) : kernel none (some q) = normSq q • star q := by
  simp [kernel, frameKernel, framePair, frame, Fin.sum_univ_two]

-- Review role: MAIN | QuaternionicCompactNormCubic.infinity_diagonal
theorem infinity_diagonal : kernel none none = 1 := by
  simp [kernel, frameKernel, framePair, frame, Fin.sum_univ_two]

/-- The existing twelve-slot affine features extend by their final cubic slot
at infinity, retaining the same finite real Hilbert carrier. -/
-- Review role: SUPPORT | QuaternionicCompactNormCubic.feature
def feature : Label → (Fin 6 × Fin 2) → ℍ
  | some q => QuaternionicWeightedCubicEvaluation.feature q
  | none => Pi.single ((5 : Fin 6), (1 : Fin 2)) 1

/-- Including infinity does not replace the positive evaluation pairing:
these are precisely its full quaternionic feature contractions. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.feature_contraction
theorem feature_contraction (p q : Label) :
    (∑ i, feature p i * star (feature q i)) = kernel p q := by
  cases p with
  | none =>
    cases q with
    | none => simp [feature, Pi.single_apply, infinity_diagonal]
    | some q =>
      simp only [feature, Pi.single_apply]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      change star (normSq q • q) = _
      rw [infinity_row, Quaternion.star_smul]
  | some p =>
    cases q with
    | none =>
      simp only [feature, Pi.single_apply]
      simp only [apply_ite, star_one, star_zero, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change normSq p • p = _
      exact (infinity_column p).symm
    | some q =>
      exact (QuaternionicWeightedCubicEvaluation.feature_contraction p q).trans
        (affine_kernel p q).symm

private theorem origin_column (q : ℍ) : kernel (some q) (some 0) = 1 := by
  rw [affine_kernel, QuaternionicWeightedCubicAudit.kernel_zero_right]

private theorem origin_row (q : ℍ) : kernel (some 0) (some q) = 1 := by
  rw [affine_kernel, QuaternionicWeightedCubicAudit.kernel_zero_left]

private def marker : ℍ := QuaternionicCubicMeasureObstruction.marker

-- Review role: SUPPORT | QuaternionicCompactNormCubic.probe
def probe : Fin 4 → Label := ![some 0, some marker, some (-marker), none]

-- Review role: SUPPORT | QuaternionicCompactNormCubic.product
def product (a b : Fin 4) (q : Label) : ℍ :=
  kernel (probe a) q * kernel q (probe b)

private def excess : Label → ℝ
  | some q => (1/2:ℝ) * normSq q + q.re ^ 2
  | none => 0

@[simp] private theorem probe_zero : probe 0 = some 0 := rfl
@[simp] private theorem probe_one : probe 1 = some marker := rfl
@[simp] private theorem probe_two : probe 2 = some (-marker) := rfl
@[simp] private theorem probe_three : probe 3 = none := rfl

private theorem excess_nonneg (q : Label) : 0 ≤ excess q := by
  cases q with
  | none => simp [excess]
  | some q =>
    exact add_nonneg (mul_nonneg (by norm_num) Quaternion.normSq_nonneg) (sq_nonneg q.re)

private theorem excess_identity (q : Label) :
    (product 0 1 q).re + (product 0 2 q).re - 2 * (product 0 0 q).re = excess q := by
  cases q with
  | none => simp [product, infinity_column, infinity_row, excess]
  | some q =>
    simp only [product, probe_zero, probe_one, probe_two, origin_row, origin_column,
      one_mul, mul_one, Quaternion.re_one]
    rw [affine_kernel, affine_kernel]
    change (QuaternionicWeightedCubicAudit.kernel q QuaternionicCubicMeasureObstruction.marker).re +
      (QuaternionicWeightedCubicAudit.kernel q (-QuaternionicCubicMeasureObstruction.marker)).re - 2 = _
    rw [QuaternionicWeightedCubicAudit.averaged_section]
    dsimp [excess]
    ring

private theorem weighted_diagonal_identity (q : Label) (w : ℝ)
    (hw : w * excess q = 0) :
    w * (product 1 1 q).re =
      w * (product 0 0 q).re + (1/64:ℝ) * (w * (product 3 3 q).re) := by
  cases q with
  | none =>
    norm_num [product, infinity_column, infinity_row, infinity_diagonal,
      marker, QuaternionicCubicMeasureObstruction.marker, Quaternion.normSq_def']
    ring
  | some q =>
    rcases mul_eq_zero.mp hw with hw | hq
    · simp [hw]
    · have hn : normSq q = 0 := by
        have hp := Quaternion.normSq_nonneg (a := q)
        have hs := sq_nonneg q.re
        dsimp [excess] at hq
        nlinarith
      have hq0 := Quaternion.normSq_eq_zero.mp hn
      subst q
      simp [product, origin_column, origin_row, infinity_column, infinity_row]

private def realPart : ℍ →L[ℝ] ℝ := innerSL ℝ (1 : ℍ)

private theorem realPart_apply (q : ℍ) : realPart q = q.re := by
  simp [realPart, Quaternion.inner_def]

/-- Infinity cannot supply the missing reproduction. This consumes actual
quaternionic products; real projection is taken only after their integrals.
No invariance of the measure, measurability of the label, or prescribed
normalization of the measure is added. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.no_weighted_reproduction
theorem no_weighted_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (label : X → Label) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hInt : ∀ a b : Fin 4, Integrable (fun x => w x • product a b (label x)) μ)
    (hrep : ∀ a b : Fin 4,
      (∫ x, w x • product a b (label x) ∂μ) = kernel (probe a) (probe b)) : False := by
  have hi (a b : Fin 4) : Integrable (fun x => w x * (product a b (label x)).re) μ := by
    simpa only [realPart_apply, Quaternion.re_smul] using
      realPart.integrable_comp (hInt a b)
  have hr (a b : Fin 4) :
      (∫ x, w x * (product a b (label x)).re ∂μ) = (kernel (probe a) (probe b)).re := by
    simpa only [realPart_apply, Quaternion.re_smul, hrep a b] using
      realPart.integral_comp_comm (hInt a b)
  let g : X → ℝ := fun x => w x * excess (label x)
  have hg : g = (fun x => w x * (product 0 1 (label x)).re +
      w x * (product 0 2 (label x)).re - 2 * (w x * (product 0 0 (label x)).re)) := by
    funext x
    dsimp [g]
    rw [← excess_identity]
    ring
  have hig : Integrable g μ := by
    rw [hg]
    exact ((hi 0 1).add (hi 0 2)).sub ((hi 0 0).const_mul 2)
  have hrg : (∫ x, g x ∂μ) = 0 := by
    have hsub := integral_sub ((hi 0 1).add (hi 0 2)) ((hi 0 0).const_mul 2)
    have hadd := integral_add (hi 0 1) (hi 0 2)
    simp only [Pi.add_apply] at hsub hadd
    rw [hg, hsub, hadd, integral_const_mul, hr, hr, hr]
    norm_num [origin_row]
  have hzero : ∀ᵐ x ∂μ, w x * excess (label x) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hw x)
      (excess_nonneg (label x))) hig).mp hrg
  have hdiag : (∫ x, w x * (product 1 1 (label x)).re ∂μ) =
      (∫ x, w x * (product 0 0 (label x)).re ∂μ) +
      (1/64:ℝ) * (∫ x, w x * (product 3 3 (label x)).re ∂μ) := by
    calc
      _ = ∫ x, w x * (product 0 0 (label x)).re +
          (1/64:ℝ) * (w x * (product 3 3 (label x)).re) ∂μ :=
        integral_congr_ae (by
          filter_upwards [hzero] with x hx
          exact weighted_diagonal_identity (label x) (w x) hx)
      _ = _ := by rw [integral_add (hi 0 0) ((hi 3 3).const_mul (1/64)),
          integral_const_mul]
  rw [hr, hr, hr] at hdiag
  norm_num [affine_kernel, origin_row, infinity_diagonal, marker,
    QuaternionicCubicMeasureObstruction.marker, QuaternionicWeightedCubicAudit.diagonal,
    Quaternion.normSq_def'] at hdiag
  rw [← Quaternion.coe_div (125 : ℝ) (64 : ℝ)] at hdiag
  norm_num only [Quaternion.re_coe] at hdiag

/-- No positive point-evaluation measure on the full affine-plus-infinity
label set reproduces the specified compact kernel. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.no_reproducing_measure
theorem no_reproducing_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (label : X → Label)
    (hInt : ∀ a b : Fin 4,
      Integrable (fun x => kernel (probe a) (label x) * kernel (label x) (probe b)) μ)
    (hrep : ∀ a b : Fin 4,
      (∫ x, kernel (probe a) (label x) * kernel (label x) (probe b) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  apply no_weighted_reproduction μ label (fun _ => 1) (fun _ => by norm_num)
  · simpa only [one_smul] using hInt
  · simpa only [one_smul] using hrep

/-- A real scalar change of the two value frames. -/
-- Review role: SUPPORT | QuaternionicCompactNormCubic.gaugeKernel
def gaugeKernel (g : Label → ℝ) (p q : Label) : ℍ :=
  (g p * g q) • kernel p q

private theorem gauge_product (g : Label → ℝ) (a b : Fin 4) (q : Label) :
    gaugeKernel g (probe a) q * gaugeKernel g q (probe b) =
      (g (probe a) * g (probe b)) • ((g q)^2 • product a b q) := by
  simp only [gaugeKernel, product, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- Every nonzero real frame normalization has the same obstruction, even
if the sampling space includes infinity or the measure is not invariant. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.no_gauged_reproduction
theorem no_gauged_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (label : X → Label) (g : Label → ℝ)
    (hg : ∀ a : Fin 4, g (probe a) ≠ 0)
    (hInt : ∀ a b : Fin 4, Integrable (fun x =>
      gaugeKernel g (probe a) (label x) * gaugeKernel g (label x) (probe b)) μ)
    (hrep : ∀ a b : Fin 4,
      (∫ x, gaugeKernel g (probe a) (label x) *
        gaugeKernel g (label x) (probe b) ∂μ) = gaugeKernel g (probe a) (probe b)) : False := by
  apply no_weighted_reproduction μ label (fun x => (g (label x))^2)
    (fun x => sq_nonneg _)
  · intro a b
    have hc : g (probe a) * g (probe b) ≠ 0 := mul_ne_zero (hg a) (hg b)
    have heq : (fun x => (g (label x))^2 • product a b (label x)) =
        (fun x => (g (probe a) * g (probe b))⁻¹ •
          (gaugeKernel g (probe a) (label x) * gaugeKernel g (label x) (probe b))) := by
      funext x
      rw [gauge_product, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [heq]
    exact (hInt a b).smul ((g (probe a) * g (probe b))⁻¹ : ℝ)
  · intro a b
    have hc : g (probe a) * g (probe b) ≠ 0 := mul_ne_zero (hg a) (hg b)
    have heq : (fun x => (g (label x))^2 • product a b (label x)) =
        (fun x => (g (probe a) * g (probe b))⁻¹ •
          (gaugeKernel g (probe a) (label x) * gaugeKernel g (label x) (probe b))) := by
      funext x
      rw [gauge_product, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [heq, integral_smul, hrep, gaugeKernel, smul_smul, inv_mul_cancel₀ hc, one_smul]

-- Review role: SUPPORT | QuaternionicCompactNormCubic.unitScale
def unitScale : Label → ℝ
  | some q => (Real.sqrt (1 + normSq q))⁻¹
  | none => 1

-- Review role: SUPPORT | QuaternionicCompactNormCubic.unitFrame
def unitFrame (p : Label) : Fin 2 → ℍ := unitScale p • frame p

-- Review role: SUPPORT | QuaternionicCompactNormCubic.normalizedKernel
def normalizedKernel (p q : Label) : ℍ := frameKernel (unitFrame p) (unitFrame q)

private theorem unitScale_ne_zero (p : Label) : unitScale p ≠ 0 := by
  cases p with
  | none => norm_num [unitScale]
  | some q =>
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by
      have hn := Quaternion.normSq_nonneg (a := q)
      linarith)))

private theorem framePair_smul (a b : ℝ) (u v : Fin 2 → ℍ) :
    framePair (a • u) (b • v) = (a*b) • framePair u v := by
  simp only [framePair, Pi.smul_apply, Quaternion.star_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, Finset.smul_sum]
  simp only [mul_comm a b]

/-- Unit-normalized homogeneous frames give precisely the real gauge of the
same norm-cubic pairing, not an independently chosen compact kernel. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.normalized_eq_gauge
theorem normalized_eq_gauge (p q : Label) :
    normalizedKernel p q = gaugeKernel (fun x => (unitScale x)^3) p q := by
  unfold normalizedKernel frameKernel unitFrame
  rw [framePair_smul, Quaternion.normSq_smul]
  simp only [smul_smul, gaugeKernel, kernel, frameKernel]
  congr 1
  ring

/-- The frame normalization is calculated using the actual quaternion norm. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.unitFrame_norm
theorem unitFrame_norm (p : Label) : (∑ i, normSq (unitFrame p i)) = 1 := by
  cases p with
  | none => simp [unitFrame, unitScale, frame, Fin.sum_univ_two]
  | some q =>
    have hpos : 0 < 1 + normSq q := by
      have hn := Quaternion.normSq_nonneg (a := q)
      linarith
    have hs := Real.sq_sqrt (le_of_lt hpos)
    have hn := ne_of_gt (Real.sqrt_pos.2 hpos)
    simp only [unitFrame, unitScale, frame, Fin.sum_univ_two, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Quaternion.normSq_smul]
    have ho : normSq (1 : ℍ) = 1 := by norm_num [Quaternion.normSq_def']
    rw [ho]
    field_simp
    nlinarith

/-- The normalized diagonal is the identity in the same quaternion value fiber. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.normalized_diagonal
theorem normalized_diagonal (p : Label) : normalizedKernel p p = 1 := by
  have hp : framePair (unitFrame p) (unitFrame p) = (1 : ℍ) := by
    simp only [framePair, Fin.sum_univ_two, Quaternion.self_mul_star]
    have hn := unitFrame_norm p
    simp only [Fin.sum_univ_two] at hn
    simpa using congrArg (fun x : ℝ => (x : ℍ)) hn
  simp [normalizedKernel, frameKernel, hp]

/-- The whole compact normalized frame kernel has no positive scalar
point-evaluation reproducing measure, including measures charging infinity. -/
-- Review role: MAIN | QuaternionicCompactNormCubic.no_normalized_reproduction
theorem no_normalized_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (label : X → Label)
    (hInt : ∀ a b : Fin 4, Integrable (fun x =>
      normalizedKernel (probe a) (label x) * normalizedKernel (label x) (probe b)) μ)
    (hrep : ∀ a b : Fin 4,
      (∫ x, normalizedKernel (probe a) (label x) *
        normalizedKernel (label x) (probe b) ∂μ) = normalizedKernel (probe a) (probe b)) : False := by
  apply no_gauged_reproduction μ label (fun x => (unitScale x)^3)
    (fun a => pow_ne_zero _ (unitScale_ne_zero (probe a)))
  · simpa only [normalized_eq_gauge] using hInt
  · simpa only [normalized_eq_gauge] using hrep

end Drk.FPL.QuaternionicCompactNormCubic
