import SelbergZeta.LocalEllipticEstimate
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
L² a priori elliptic estimates on the smooth coordinate core. In particular,
the full (inhomogeneous) H² energy is bounded by 3/2 times the squared graph
norm of the coordinate Laplacian. Passing this estimate to arbitrary weak
solutions and localizing on quotient charts are not asserted here.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

def coordinateSquaredL2 (f : ℝ × ℝ → ℂ) : ℝ := ∫ p, ‖f p‖ ^ 2

theorem coordinateSquaredL2_nonnegative (f : ℝ × ℝ → ℂ) :
    0 ≤ coordinateSquaredL2 f := integral_nonneg fun _ ↦ sq_nonneg _

theorem coordinateL2_pairing {f g : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ p, star (f p) * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
  rw [hp, hq]
  simp [RCLike.inner_apply, mul_comm]

theorem coordinateL2_pairing_integrable {f g : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p ↦ star (f p) * g p) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
  rw [hp, hq]
  simp [RCLike.inner_apply, mul_comm]

theorem coordinateSquaredL2_pairing (f : ℝ × ℝ → ℂ) :
    (coordinateSquaredL2 f : ℂ) = ∫ p, star (f p) * f p := by
  unfold coordinateSquaredL2
  calc
    ((∫ p, ‖f p‖ ^ 2 : ℝ) : ℂ) = ∫ p, ((‖f p‖ ^ 2 : ℝ) : ℂ) :=
      integral_complex_ofReal.symm
    _ = ∫ p, star (f p) * f p := ?_
  apply integral_congr_ae
  filter_upwards with p
  simpa only [RCLike.star_def, Complex.ofReal_pow] using (Complex.conj_mul' (f p)).symm

theorem coordinateSquaredL2_eq_norm {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) :
    coordinateSquaredL2 f = ‖hf.toLp f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [coordinateSquaredL2_pairing, ← coordinateL2_pairing hf hf,
    inner_self_eq_norm_sq_to_K]
  norm_cast

theorem coordinateSmooth_memLp {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : MemLp f 2 volume :=
  hf.continuous.memLp_of_hasCompactSupport hc

theorem coordinateLaplacian_memLp {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (coordinateLaplacian f) 2 volume :=
  (coordinateSmooth_memLp (coordinateDerivative_smooth (coordinateDerivative_smooth hf _) _)
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _)).add
    (coordinateSmooth_memLp (coordinateDerivative_smooth (coordinateDerivative_smooth hf _) _)
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _))

/-- First derivatives are controlled by the value and Laplacian norms. -/
theorem coordinateGradient_laplacian_bound {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    coordinateSquaredL2 (coordinateDerivative f (1, 0)) +
      coordinateSquaredL2 (coordinateDerivative f (0, 1)) ≤
        ‖(coordinateSmooth_memLp hf hc).toLp f‖ *
          ‖(coordinateLaplacian_memLp hf hc).toLp (coordinateLaplacian f)‖ := by
  have h0 := coordinateSmooth_memLp hf hc
  have hΔ := coordinateLaplacian_memLp hf hc
  have hd (e : ℝ × ℝ) := coordinateSmooth_memLp (coordinateDerivative_smooth hf e)
    (hc.fderiv_apply ℝ e)
  have hi (e : ℝ × ℝ) : Integrable (fun p ↦ star (coordinateDerivative f e p) *
      coordinateDerivative f e p) := coordinateL2_pairing_integrable (hd e) (hd e)
  have h := coordinateLaplacian_green
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hc
  rw [← coordinateL2_pairing h0 hΔ] at h
  simp only [dirichletDensity] at h
  rw [integral_add (hi _) (hi _), ← coordinateSquaredL2_pairing,
    ← coordinateSquaredL2_pairing, ← Complex.ofReal_add] at h
  have he : ‖inner ℂ (h0.toLp f) (hΔ.toLp (coordinateLaplacian f))‖ =
      coordinateSquaredL2 (coordinateDerivative f (1, 0)) +
        coordinateSquaredL2 (coordinateDerivative f (0, 1)) := by
    rw [h, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
    exact add_nonneg (coordinateSquaredL2_nonnegative _) (coordinateSquaredL2_nonnegative _)
  rw [← he]
  exact norm_inner_le_norm _ _

theorem coordinateHessian_laplacian_norm {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    coordinateSquaredL2 (coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0)) +
      2 * coordinateSquaredL2 (coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1)) +
      coordinateSquaredL2 (coordinateDerivative (coordinateDerivative f (0, 1)) (0, 1)) =
      coordinateSquaredL2 (coordinateLaplacian f) := by
  have hd (e d : ℝ × ℝ) := coordinateSmooth_memLp
    (coordinateDerivative_smooth (coordinateDerivative_smooth hf e) d)
    ((hc.fderiv_apply ℝ e).fderiv_apply ℝ d)
  have hi (e d : ℝ × ℝ) : Integrable (fun p ↦
      star (coordinateDerivative (coordinateDerivative f e) d p) *
        coordinateDerivative (coordinateDerivative f e) d p) :=
    coordinateL2_pairing_integrable (hd e d) (hd e d)
  have hsum : Integrable (fun p ↦
      star (coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0) p) *
        coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0) p +
      2 * (star (coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1) p) *
        coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1) p)) :=
    (hi _ _).add ((hi _ _).const_mul 2)
  apply Complex.ofReal_injective
  push_cast
  rw [coordinateSquaredL2_pairing (coordinateLaplacian f),
    coordinateLaplacian_hessian_identity hf hc]
  unfold coordinateHessianDensity
  rw [integral_add hsum (hi _ _),
    integral_add (hi _ _) ((hi _ _).const_mul 2), integral_const_mul,
    coordinateSquaredL2_pairing, coordinateSquaredL2_pairing, coordinateSquaredL2_pairing]

/-- A concrete H² estimate on the smooth core, without a regularity assumption
or a pre-supplied elliptic estimate. -/
theorem coordinateSmooth_h2_estimate {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    coordinateSquaredL2 f +
      (coordinateSquaredL2 (coordinateDerivative f (1, 0)) +
        coordinateSquaredL2 (coordinateDerivative f (0, 1))) +
      (coordinateSquaredL2 (coordinateDerivative (coordinateDerivative f (1, 0)) (1, 0)) +
        2 * coordinateSquaredL2 (coordinateDerivative (coordinateDerivative f (1, 0)) (0, 1)) +
        coordinateSquaredL2 (coordinateDerivative (coordinateDerivative f (0, 1)) (0, 1))) ≤
      (3 / 2 : ℝ) * (coordinateSquaredL2 f + coordinateSquaredL2 (coordinateLaplacian f)) := by
  rw [coordinateHessian_laplacian_norm hf hc]
  have h := coordinateGradient_laplacian_bound hf hc
  rw [coordinateSquaredL2_eq_norm (coordinateSmooth_memLp hf hc),
    coordinateSquaredL2_eq_norm (coordinateLaplacian_memLp hf hc)]
  nlinarith [sq_nonneg (‖(coordinateSmooth_memLp hf hc).toLp f‖ -
    ‖(coordinateLaplacian_memLp hf hc).toLp (coordinateLaplacian f)‖)]

end SelbergZeta
