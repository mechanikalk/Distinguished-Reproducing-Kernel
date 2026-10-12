import Drk.Papers.NoFreeParameters.OctonionicCubicPositivity
import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicAudit

/-!
The norm-weighted cubic on the full real Fano octonion carrier fails exact
positive point-evaluation reproduction. The proof retains the explicitly
parenthesized octonion product in the integral. Only the real component of
actual origin-row identities is taken; no associative octonion algebra,
unit-octonion group, or scalar convolution is assumed.

The three probe labels lie in a real line, but the sampling labels range
through ALL eight real coordinates. Consequently the conclusion does not
assume that a reproducing measure restricts to a quaternionic subalgebra.
Candidate identification remains a separate obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicWeightedCubicMeasure

open MeasureTheory OctonionicBoundaryObstruction

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.normSq
def normSq (q : Horizontal) : ℝ := q.1 ^ 2 + gram q.2 q.2

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.kernel
def kernel (q r : Horizontal) : Horizontal :=
  let τ := (1, (0 : Vertical)) + octMul q (octConj r)
  normSq τ • τ

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.marker
def marker : Horizontal := (1 / 2, 0)

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.probe
def probe : Fin 3 → Horizontal := ![0, marker, -marker]

private theorem normSq_nonneg (q : Horizontal) : 0 ≤ normSq q := by
  unfold normSq gram
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))

private theorem normSq_zero (q : Horizontal) (h : normSq q = 0) : q = 0 := by
  have hg : 0 ≤ gram q.2 q.2 := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hr : q.1 = 0 := by dsimp [normSq] at h; nlinarith [sq_nonneg q.1]
  have hv : gram q.2 q.2 = 0 := by simpa [normSq, hr] using h
  apply Prod.ext hr
  funext i
  have hi : q.2 i * q.2 i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (q.2 j))).mp hv
      i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private theorem one_mul (q : Horizontal) : octMul (1, 0) q = q := by
  apply Prod.ext
  · simp [octMul, gram]
  · funext i
    fin_cases i <;> simp [octMul, cross, Matrix.vecHead, Matrix.vecTail]

private theorem mul_one (q : Horizontal) : octMul q (1, 0) = q := by
  apply Prod.ext
  · simp [octMul, gram]
  · funext i
    fin_cases i <;> simp [octMul, cross, Matrix.vecHead, Matrix.vecTail]

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.kernel_zero_left
theorem kernel_zero_left (q : Horizontal) : kernel 0 q = (1, 0) := by
  simp [kernel, normSq, octMul, octConj, gram, cross, Fin.sum_univ_succ]

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.kernel_zero_right
theorem kernel_zero_right (q : Horizontal) : kernel q 0 = (1, 0) := by
  simp [kernel, normSq, octMul, octConj, gram, cross, Fin.sum_univ_succ]

private theorem octMul_real (q : Horizontal) (a : ℝ) : octMul q (a, 0) = a • q := by
  apply Prod.ext
  · simp [octMul, gram, mul_comm]
  · funext i
    fin_cases i <;> simp [octMul, cross, Matrix.vecHead, Matrix.vecTail]

private theorem kernel_real (q : Horizontal) (a : ℝ) :
    kernel q (a, 0) = normSq ((1, (0 : Vertical)) + a • q) • ((1, 0) + a • q) := by
  unfold kernel
  rw [show octConj (a, (0 : Vertical)) = (a, 0) by simp [octConj], octMul_real]

private theorem normSq_affine (q : Horizontal) (a : ℝ) :
    normSq ((1, (0 : Vertical)) + a • q) = 1 + 2 * a * q.1 + a ^ 2 * normSq q := by
  simp [normSq, gram, Fin.sum_univ_succ]
  ring

-- Review role: MAIN | OctonionicWeightedCubicMeasure.averaged_section
theorem averaged_section (q : Horizontal) :
    (kernel q marker).1 + (kernel q (-marker)).1 =
      2 + (1 / 2 : ℝ) * normSq q + q.1 ^ 2 := by
  rw [marker, show -((1 / 2, 0) : Horizontal) = (-1 / 2, 0) by ext <;> norm_num]
  rw [kernel_real, kernel_real, normSq_affine, normSq_affine]
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
  ring

-- Review role: MAIN | OctonionicWeightedCubicMeasure.marker_diagonal
theorem marker_diagonal : kernel marker marker = (125 / 64, 0) := by
  rw [marker, kernel_real, normSq_affine]
  apply Prod.ext
  · norm_num [normSq, gram]
  · funext i
    norm_num

-- Review role: SUPPORT | OctonionicWeightedCubicMeasure.probes_inside
theorem probes_inside (a : Fin 3) : normSq (probe a) < 1 := by
  fin_cases a <;> norm_num [probe, marker, normSq, gram]

/-- This full-valued extension restricts to exactly the tested quaternionic
kernel on the calculated associative slice. The measure proof below does
NOT infer restriction of the sampling measure from this identity. -/
-- Review role: BRIDGE | OctonionicWeightedCubicMeasure.kernel_quaternionSlice
theorem kernel_quaternionSlice (q r : Quaternion ℝ) :
    kernel (OctonionicCircleContraction.quaternionSlice q)
      (OctonionicCircleContraction.quaternionSlice r) =
    OctonionicCircleContraction.quaternionSlice
      (QuaternionicWeightedCubicAudit.kernel q r) := by
  unfold kernel QuaternionicWeightedCubicAudit.kernel
  rw [OctonionicCubicPositivity.quaternionSlice_conj,
    OctonionicCubicPositivity.quaternionSlice_product]
  have hone : (1, (0 : Vertical)) = OctonionicCircleContraction.quaternionSlice 1 := by
    simp [OctonionicCircleContraction.quaternionSlice]
    funext i
    fin_cases i <;> rfl
  rw [hone, ← map_add]
  change normSq (OctonionicCircleContraction.quaternionSlice (1 + q * star r)) • _ = _
  rw [show normSq (OctonionicCircleContraction.quaternionSlice (1 + q * star r)) =
    Quaternion.normSq (1 + q * star r) from
    OctonionicCubicPositivity.quaternionSlice_normSq _]
  exact (map_smul _ _ _).symm

private def realPart : Horizontal →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Vertical

/-- The SAME octonion-valued kernel cannot reproduce against any positive
sampling measure, even at these three strictly interior labels. -/
-- Review role: MAIN | OctonionicWeightedCubicMeasure.no_positive_reproducing_measure
theorem no_positive_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hInt : ∀ a b : Fin 3, Integrable (fun x =>
      octMul (kernel (probe a) (label x)) (kernel (label x) (probe b))) μ)
    (hrep : ∀ a b : Fin 3, (∫ x,
      octMul (kernel (probe a) (label x)) (kernel (label x) (probe b)) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  have hI0 : Integrable (fun _ : X => ((1, 0) : Horizontal)) μ := by
    simpa [probe, kernel_zero_left, kernel_zero_right, one_mul] using hInt 0 0
  have hIp : Integrable (fun x => kernel (label x) marker) μ := by
    simpa [probe, kernel_zero_left, one_mul] using hInt 0 1
  have hIm : Integrable (fun x => kernel (label x) (-marker)) μ := by
    simpa [probe, kernel_zero_left, one_mul] using hInt 0 2
  have hR0 : (∫ _ : X, ((1, 0) : Horizontal) ∂μ) = (1, 0) := by
    simpa [probe, kernel_zero_left, kernel_zero_right, one_mul] using hrep 0 0
  have hRp : (∫ x, kernel (label x) marker ∂μ) = (1, 0) := by
    simpa [probe, kernel_zero_left, one_mul] using hrep 0 1
  have hRm : (∫ x, kernel (label x) (-marker) ∂μ) = (1, 0) := by
    simpa [probe, kernel_zero_left, one_mul] using hrep 0 2
  have hi0 : Integrable (fun _ : X => (1 : ℝ)) μ := realPart.integrable_comp hI0
  have hip : Integrable (fun x => (kernel (label x) marker).1) μ :=
    realPart.integrable_comp hIp
  have him : Integrable (fun x => (kernel (label x) (-marker)).1) μ :=
    realPart.integrable_comp hIm
  have hr0 : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    simpa only [hR0] using realPart.integral_comp_comm hI0
  have hrp : (∫ x, (kernel (label x) marker).1 ∂μ) = 1 := by
    simpa only [hRp] using realPart.integral_comp_comm hIp
  have hrm : (∫ x, (kernel (label x) (-marker)).1 ∂μ) = 1 := by
    simpa only [hRm] using realPart.integral_comp_comm hIm
  let g : X → ℝ := fun x => (1 / 2 : ℝ) * normSq (label x) + (label x).1 ^ 2
  have hg : g = (fun x => ((kernel (label x) marker).1 +
      (kernel (label x) (-marker)).1) - 2 * 1) := by
    funext x
    rw [averaged_section]
    dsimp [g]
    ring
  have hig : Integrable g μ := by
    rw [hg]
    exact (hip.add him).sub (hi0.const_mul 2)
  have hrg : (∫ x, g x ∂μ) = 0 := by
    have hadd := integral_add hip him
    have hsub := integral_sub (hip.add him) (hi0.const_mul 2)
    simp only [Pi.add_apply] at hadd hsub
    rw [hg, hsub, hadd, integral_const_mul, hr0, hrp, hrm]
    norm_num
  have hzero : ∀ᵐ x ∂μ, label x = 0 := by
    have hn := (integral_eq_zero_iff_of_nonneg
      (fun x => add_nonneg (mul_nonneg (by norm_num) (normSq_nonneg (label x)))
        (sq_nonneg (label x).1)) hig).mp hrg
    filter_upwards [hn] with x hx
    apply normSq_zero
    have hN := normSq_nonneg (label x)
    have hsq := sq_nonneg (label x).1
    dsimp [g] at hx
    nlinarith
  have hdiag : (∫ x,
      octMul (kernel (probe 1) (label x)) (kernel (label x) (probe 1)) ∂μ) = (1, 0) := by
    calc
      _ = ∫ _ : X, ((1, 0) : Horizontal) ∂μ := integral_congr_ae (by
        filter_upwards [hzero] with x hx
        rw [hx, kernel_zero_left, kernel_zero_right, one_mul])
      _ = (1, 0) := hR0
  have hbad := congrArg (fun q : Horizontal => q.1) (hrep 1 1)
  rw [hdiag] at hbad
  norm_num [probe, marker_diagonal] at hbad

end Drk.FPL.OctonionicWeightedCubicMeasure
