import ManuscriptCompactCancellation
import ManuscriptSharpShell

noncomputable section
open Set Finset Filter
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

/-- Dividing the physical square-root weighted shell mass by the square root of
the scale gives the interval test against ordinary split-prime logarithms. -/
theorem manuscriptShellMass_div_sqrt_eq {x : ℝ} (hx : 0 < x) :
    manuscriptShellMass x / Real.sqrt x = 2 * ((∑' n : ℕ, manuscriptSplitLog n *
      (Icc (1/2:ℝ) 4).indicator (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (n/x)) / x) := by
  let ψ := (Icc (1/2:ℝ) 4).indicator (fun t : ℝ ↦ (Real.sqrt t)⁻¹)
  have hsup : Function.support ψ ⊆ Icc (1/2:ℝ) 4 := Set.support_indicator_subset
  rw [manuscriptSplitLog_tsum_eq_split_window hsup hx,manuscriptShellMass,manuscriptPrimeShell,
    Finset.sum_filter,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  have hhi : (p:ℝ) ≤ 4*x :=
    (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.pos
  by_cases hlo : x/2 ≤ (p:ℝ)
  · have hm : (p:ℝ)/x ∈ Icc (1/2:ℝ) 4 := ⟨(le_div_iff₀ hx).mpr (by linarith),
      (div_le_iff₀ hx).mpr hhi⟩
    simp only [ψ,if_pos hlo,indicator_of_mem hm,Real.sqrt_div hp0.le,inv_div]
    field_simp [hx.ne',(Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr hp0).ne']
    nlinarith [Real.sq_sqrt hx.le,congrArg (fun t : ℝ ↦ t * Real.log p) (Real.sq_sqrt hx.le)]
  · have hm : (p:ℝ)/x ∉ Icc (1/2:ℝ) 4 := by
      intro hm
      have := (le_div_iff₀ hx).mp hm.1
      linarith
    simp only [ψ,if_neg hlo,indicator_of_notMem hm,zero_div,mul_zero]

/-- The logarithmic split-prime mass in the complete physical shell has an
exact square-root leading coefficient. -/
theorem tendsto_manuscriptShellMass_div_sqrt :
    Tendsto (fun x : ℝ ↦ manuscriptShellMass x / Real.sqrt x) atTop (𝓝 (4-Real.sqrt 2)) := by
  have e := tendsto_manuscriptSplitLog_sqrt_shell.const_mul 2
  have he : (2:ℝ)*((1/2)*(4-Real.sqrt 2)) = 4-Real.sqrt 2 := by ring
  rw [he] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (manuscriptShellMass_div_sqrt_eq hx).symm

/-- The constant compact Fourier frequency has an explicit positive limiting
amplitude on the square-root scale. -/
theorem tendsto_manuscriptZeroMode_norm_div_sqrt :
    Tendsto (fun x : ℝ ↦ ‖manuscriptZeroMode x‖/Real.sqrt x)
      atTop (𝓝 (((2-Real.sqrt 2)/4)*(4-Real.sqrt 2))) := by
  simpa only [manuscriptZeroMode,manuscriptOrbit_zero_eq_shellMass,mul_div_assoc] using
    tendsto_manuscriptShellMass_div_sqrt.const_mul ((2-Real.sqrt 2)/4)

/-- The constant mode is real, so its normalized complex amplitude has the
same positive limiting value as its norm. -/
theorem tendsto_manuscriptZeroMode_div_sqrt :
    Tendsto (fun x : ℝ ↦ manuscriptZeroMode x/(Real.sqrt x:ℂ))
      atTop (𝓝 ((((2-Real.sqrt 2)/4)*(4-Real.sqrt 2):ℝ):ℂ)) := by
  have h := tendsto_manuscriptShellMass_div_sqrt.const_mul ((2-Real.sqrt 2)/4)
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  apply hc.congr
  intro x
  simp only [Function.comp_apply,manuscriptZeroMode,manuscriptOrbit_zero_value, Complex.ofReal_mul,
    Complex.ofReal_div,mul_div_assoc]

/-- The nonconstant compact frequencies in the canonical finite band cancel
the full square-root main term of its constant frequency. -/
theorem tendsto_manuscriptNonzeroModes_div_sqrt :
    Tendsto (fun x : ℝ ↦ manuscriptNonzeroModes x/(Real.sqrt x:ℂ))
      atTop (𝓝 (-((((2-Real.sqrt 2)/4)*(4-Real.sqrt 2):ℝ):ℂ))) := by
  have h := tendsto_compactPrimeSum_div_sqrt.sub tendsto_manuscriptZeroMode_div_sqrt
  rw [zero_sub] at h
  apply h.congr
  intro x
  rw [←manuscriptNonzeroModes_add_zero,add_div,add_sub_cancel_right]

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscriptShellMass_div_sqrt_eq
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptShellMass_div_sqrt
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptZeroMode_norm_div_sqrt
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptZeroMode_div_sqrt
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptNonzeroModes_div_sqrt
