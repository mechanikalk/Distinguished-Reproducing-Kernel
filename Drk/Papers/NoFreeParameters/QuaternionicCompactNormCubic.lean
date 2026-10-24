import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicAudit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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

end Drk.FPL.QuaternionicCompactNormCubic
