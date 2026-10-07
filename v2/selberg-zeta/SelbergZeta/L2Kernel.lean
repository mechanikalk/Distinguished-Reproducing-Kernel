import SelbergZeta.HilbertSchmidt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
Construction of a bounded operator from an L² family of Hilbert-space kernel rows.
For a countable Hilbert basis, Parseval and Tonelli identify its Hilbert--Schmidt
energy with the integral of squared row norms. The special case E = L²(Y) is the
usual square-integrable kernel operator, with the inner-product conjugation
convention made explicit.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SelbergZeta

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The row pairing is linear in the input vector. -/
def kernelAnalysisLinear (K : Lp E 2 μ) : E →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := ((Lp.memLp K).inner_const f).toLp (fun x ↦ inner ℂ (K x) f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (fun x ↦ inner_add_right (K x) f g)
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (fun x ↦ inner_smul_right (K x) f c)

theorem kernelAnalysisLinear_apply_ae (K : Lp E 2 μ) (f : E) :
    kernelAnalysisLinear K f =ᵐ[μ] fun x ↦ inner ℂ (K x) f :=
  MemLp.coeFn_toLp ((Lp.memLp K).inner_const f)

theorem kernelAnalysisLinear_norm_le (K : Lp E 2 μ) (f : E) :
    ‖kernelAnalysisLinear K f‖ ≤ ‖K‖ * ‖f‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [kernelAnalysisLinear_apply_ae K f] with x hx
  rw [hx, mul_comm]
  exact norm_inner_le_norm _ _

/-- The continuous operator defined by a square-integrable family of rows. -/
def kernelAnalysis (K : Lp E 2 μ) : E →L[ℂ] Lp ℂ 2 μ :=
  (kernelAnalysisLinear K).mkContinuous ‖K‖ (kernelAnalysisLinear_norm_le K)

theorem kernelAnalysis_apply_ae (K : Lp E 2 μ) (f : E) :
    kernelAnalysis K f =ᵐ[μ] fun x ↦ inner ℂ (K x) f :=
  kernelAnalysisLinear_apply_ae K f

theorem kernelAnalysis_norm_le (K : Lp E 2 μ) : ‖kernelAnalysis K‖ ≤ ‖K‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

omit [InnerProductSpace ℂ E] in
/-- The L² norm identity in extended nonnegative form. -/
theorem l2_norm_sq_eq_lintegral (K : Lp E 2 μ) :
    ENNReal.ofReal (‖K‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖K x‖ ^ 2) ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := (K : X → E))
    (p := 2) (by norm_num)
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, Lp.enorm_def] using h

/-- Parseval under the integral: the constructed operator has finite energy. -/
theorem kernelAnalysis_energy {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ E)
    (K : Lp E 2 μ) :
    hilbertSchmidtEnergy b (kernelAnalysis K) = ENNReal.ofReal (‖K‖ ^ 2) := by
  unfold hilbertSchmidtEnergy
  simp_rw [l2_norm_sq_eq_lintegral]
  calc
    _ = ∑' i, ∫⁻ x, ENNReal.ofReal (‖inner ℂ (K x) (b i)‖ ^ 2) ∂μ := by
      apply tsum_congr
      intro i
      apply lintegral_congr_ae
      filter_upwards [kernelAnalysis_apply_ae K (b i)] with x hx
      rw [hx]
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (‖inner ℂ (K x) (b i)‖ ^ 2) ∂μ := by
      symm
      apply lintegral_tsum
      intro i
      exact (((Lp.memLp K).inner_const (b i)).1.norm.aemeasurable.pow_const 2).ennreal_ofReal
    _ = _ := by
      apply lintegral_congr
      intro x
      simpa only [norm_inner_symm] using tsum_enorm_inner_sq b (K x)

/-- For L²-valued rows, the pairing is the usual scalar integral kernel action. -/
theorem kernelAnalysis_apply_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (K : Lp (Lp ℂ 2 ν) 2 μ) (f : Lp ℂ 2 ν) :
    kernelAnalysis K f =ᵐ[μ] fun x ↦ ∫ y, star ((K x) y) * f y ∂ν := by
  filter_upwards [kernelAnalysis_apply_ae K f] with x hx
  simpa only [L2.inner_def, RCLike.inner_apply', RCLike.star_def] using hx

variable [CompleteSpace E]

/-- Positive trace identity for the constructed L² kernel operator. -/
theorem kernelAnalysis_positive_trace {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ E) (K : Lp E 2 μ) :
    (∑' i, ENNReal.ofReal ((inner ℂ (b i)
      (((kernelAnalysis K).adjoint ∘L kernelAnalysis K) (b i))).re)) =
        ∫⁻ x, ENNReal.ofReal (‖K x‖ ^ 2) ∂μ := by
  rw [positive_diagonal_trace_eq_energy, kernelAnalysis_energy, l2_norm_sq_eq_lintegral]

end SelbergZeta
