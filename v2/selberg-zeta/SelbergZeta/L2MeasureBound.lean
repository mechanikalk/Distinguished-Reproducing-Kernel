import SelbergZeta.QuotientChartL2

/-! The L² norm bound from measure domination, stated directly on functions. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SelbergZeta

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

theorem memLp_domination_norm {N : ℕ} (h : ν ≤ (N : ℝ≥0∞) • μ)
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖(hf.of_measure_le_smul (by simp) h).toLp f‖ ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * ‖hf.toLp f‖ := by
  have hm := eLpNorm_mono_measure (p := 2) f h
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num)] at hm
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hf.2.ne) hm
  simpa only [Lp.norm_toLp, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using ht

end SelbergZeta
