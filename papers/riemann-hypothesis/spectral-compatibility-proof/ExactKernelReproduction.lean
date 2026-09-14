import SpectralCompatibility
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The single signed kernel and its exact angular/radial moment calculation.
The moments are actual integrals; the reconstructed finite sum and convergent
series return the corresponding kernel. The reduction of the full C2 integral
to these moments is derived in exact-kernel-reproduction.md, not formalized here.
No arithmetic-root admission or pair-valued produced-state action is assumed. -/

namespace CompactDualSpectrum

open Filter MeasureTheory Set
open scoped Topology

noncomputable def signedKernel (eps : ℤ) (z w : CompactChart) : ℂ :=
  (1 + (eps : ℂ) * chartOverlap z w) ^ (3 * eps)

theorem signedKernel_plus (z w : CompactChart) : signedKernel 1 z w = compactKernel z w := by
  simp [signedKernel, compactKernel, zpow_ofNat]

theorem signedKernel_minus (z w : CompactChart) :
    signedKernel (-1) z w = noncompactKernel z w := by
  simp [signedKernel, noncompactKernel, sub_eq_add_neg, zpow_ofNat]

noncomputable def angularMoment (m : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ m

noncomputable def noncompactRadialMoment (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, 2 * x ^ (m + 1)

noncomputable def compactRadialDensity (m : Fin 4) (x : ℝ) : ℝ :=
  20 * x ^ (m.val + 1) / (1 + x) ^ 6

noncomputable def compactRadialMoment (m : Fin 4) : ℝ :=
  ∫ x in Ioi (0 : ℝ), compactRadialDensity m x

theorem angular_moment (m : ℕ) : angularMoment m = 1 / ((m : ℝ) + 1) := by
  simp [angularMoment, integral_pow]

theorem noncompact_radial_moment (m : ℕ) :
    noncompactRadialMoment m = 2 / ((m : ℝ) + 2) := by
  norm_num [noncompactRadialMoment, intervalIntegral.integral_const_mul,
    integral_pow, Nat.cast_add, Nat.cast_one, add_assoc, div_eq_mul_inv]

private noncomputable def compactPrimitive (m : Fin 4) (t : ℝ) : ℝ :=
  ![10 * t ^ 2 - 20 * t ^ 3 + 15 * t ^ 4 - 4 * t ^ 5,
    (20 / 3) * t ^ 3 - 10 * t ^ 4 + 4 * t ^ 5,
    5 * t ^ 4 - 4 * t ^ 5, 4 * t ^ 5] m

private theorem compactPrimitive_derivative (m : Fin 4) (t : ℝ) :
    HasDerivAt (compactPrimitive m) (20 * t ^ (m.val + 1) * (1 - t) ^ (3 - m.val)) t := by
  have h2 := (hasDerivAt_id t).pow 2
  have h3 := (hasDerivAt_id t).pow 3
  have h4 := (hasDerivAt_id t).pow 4
  have h5 := (hasDerivAt_id t).pow 5
  fin_cases m
  · have h := (((h2.const_mul 10).sub (h3.const_mul 20)).add
      (h4.const_mul 15)).sub (h5.const_mul 4)
    convert h using 1
    dsimp [compactPrimitive]
    ring
  · have h := ((h3.const_mul (20 / 3)).sub (h4.const_mul 10)).add (h5.const_mul 4)
    convert h using 1
    dsimp [compactPrimitive]
    ring
  · have h := (h4.const_mul 5).sub (h5.const_mul 4)
    convert h using 1
    dsimp [compactPrimitive]
    ring
  · convert h5.const_mul 4 using 1
    dsimp [compactPrimitive]
    ring

private theorem compactPrimitive_radial_derivative (m : Fin 4) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y => compactPrimitive m (y / (1 + y))) (compactRadialDensity m x) x := by
  have hden : 1 + x ≠ 0 := by linarith
  have ht : HasDerivAt (fun y : ℝ => y / (1 + y)) (1 / (1 + x) ^ 2) x := by
    have h := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) hden
    convert h using 1
    dsimp
    congr 1
    ring
  have h := (compactPrimitive_derivative m (x / (1 + x))).comp x ht
  convert h using 1
  dsimp [compactRadialDensity]
  fin_cases m
  all_goals norm_num
  all_goals field_simp
  all_goals ring

private theorem compact_coordinate_limit :
    Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hi
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hden : 1 + x ≠ 0 := by linarith
  field_simp
  ring

theorem compact_radial_moment (m : Fin 4) :
    compactRadialMoment m = ![1, 2 / 3, 1, 4] m := by
  have hc : Continuous (compactPrimitive m) := by
    exact continuous_iff_continuousAt.mpr (fun t => (compactPrimitive_derivative m t).continuousAt)
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ)) (fun x hx => compactPrimitive_radial_derivative m hx)
    (fun x hx => show 0 ≤ compactRadialDensity m x from by
      have hx' : 0 < x := hx
      dsimp [compactRadialDensity]
      positivity)
    (hc.continuousAt.tendsto.comp compact_coordinate_limit)
  change (∫ x in Ioi (0 : ℝ), compactRadialDensity m x) = _
  rw [hi]
  fin_cases m <;> norm_num [compactPrimitive]

noncomputable def noncompactCoefficient (m : ℕ) : ℝ := (m + 2).choose 2

noncomputable def compactCoefficient (m : Fin 4) : ℝ := Nat.choose 3 m.val

theorem noncompact_reproducing_coefficient (m : ℕ) :
    noncompactCoefficient m ^ 2 * angularMoment m * noncompactRadialMoment m =
      noncompactCoefficient m := by
  rw [angular_moment, noncompact_radial_moment]
  dsimp [noncompactCoefficient]
  rw [Nat.cast_choose_two]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem compact_reproducing_coefficient (m : Fin 4) :
    compactCoefficient m ^ 2 * angularMoment m.val * compactRadialMoment m =
      compactCoefficient m := by
  rw [angular_moment, compact_radial_moment]
  fin_cases m <;> norm_num [compactCoefficient]

/-- One fixed-kernel factor, not the two variable factors of self-composition. -/
theorem noncompact_section_multiplier (m : ℕ) :
    noncompactCoefficient m * angularMoment m * noncompactRadialMoment m = 1 := by
  rw [angular_moment, noncompact_radial_moment]
  dsimp [noncompactCoefficient]
  rw [Nat.cast_choose_two]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem compact_section_multiplier (m : Fin 4) :
    compactCoefficient m * angularMoment m.val * compactRadialMoment m = 1 := by
  rw [angular_moment, compact_radial_moment]
  fin_cases m <;> norm_num [compactCoefficient]

/-- Angularly reduced section-coefficient evaluation by the fixed noncompact
kernel. This formal action does not assert convergence of the input series or
identify a nonholomorphic radial series with a holomorphic section. -/
noncomputable def noncompactSectionMomentAction (a : ℕ → ℂ) : ℕ → ℂ :=
  fun m => ((noncompactCoefficient m * angularMoment m *
    noncompactRadialMoment m : ℝ) : ℂ) * a m

/-- The same fixed-kernel action on all four compact homogeneous degrees. -/
noncomputable def compactSectionMomentAction (a : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun m => ((compactCoefficient m * angularMoment m.val *
    compactRadialMoment m : ℝ) : ℂ) * a m

theorem noncompactSectionMomentAction_first_return (a : ℕ → ℂ) :
    noncompactSectionMomentAction a = a := by
  funext m
  simp [noncompactSectionMomentAction, noncompact_section_multiplier]

theorem compactSectionMomentAction_first_return (a : Fin 4 → ℂ) :
    compactSectionMomentAction a = a := by
  funext m
  simp [compactSectionMomentAction, compact_section_multiplier]

theorem noncompactSectionMomentAction_recursion (n : ℕ) (a : ℕ → ℂ) :
    noncompactSectionMomentAction^[n] a = a :=
  Function.iterate_fixed (noncompactSectionMomentAction_first_return a) n

theorem compactSectionMomentAction_recursion (n : ℕ) (a : Fin 4 → ℂ) :
    compactSectionMomentAction^[n] a = a :=
  Function.iterate_fixed (compactSectionMomentAction_first_return a) n

-- The action preserves the supplied coefficient; it does not reset it to one.
example : noncompactSectionMomentAction (fun _ => 2) 0 = 2 := by
  rw [noncompactSectionMomentAction_first_return]

example : compactSectionMomentAction (fun _ => 2) 0 = 2 := by
  rw [compactSectionMomentAction_first_return]

/-- The complete convergent noncompact expansion, not just a finite-degree test. -/
theorem noncompact_reduced_reproduction (z w : CompactChart)
    (hu : ‖chartOverlap z w‖ < 1) :
    HasSum (fun m : ℕ =>
      ((noncompactCoefficient m ^ 2 * angularMoment m * noncompactRadialMoment m : ℝ) : ℂ) *
        chartOverlap z w ^ m) (signedKernel (-1) z w) := by
  simp only [noncompact_reproducing_coefficient]
  simpa [noncompactCoefficient, signedKernel_minus, noncompactKernel, one_div] using
    hasSum_choose_mul_geometric_of_norm_lt_one 2 hu

/-- All four compact degrees, with the actual improper radial moments. -/
theorem compact_reduced_reproduction (z w : CompactChart) :
    (∑ m : Fin 4,
      ((compactCoefficient m ^ 2 * angularMoment m.val * compactRadialMoment m : ℝ) : ℂ) *
        chartOverlap z w ^ m.val) = signedKernel 1 z w := by
  simp only [compact_reproducing_coefficient]
  norm_num [Fin.sum_univ_succ, compactCoefficient, signedKernel_plus, compactKernel]
  ring

/-- Recompose the current noncompact kernel coefficients using the evaluated
reproducing moments. The returned coefficients feed the next pass directly. -/
noncomputable def noncompactMomentClosure (a : ℕ → ℝ) : ℕ → ℝ :=
  fun m => a m ^ 2 * angularMoment m * noncompactRadialMoment m

/-- The same reduced composition on the four compact degrees. This is a
kernel-component calculation, not a definition of the full state update. -/
noncomputable def compactMomentClosure (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun m => a m ^ 2 * angularMoment m.val * compactRadialMoment m

/-- The first return is calculated, not supplied as a closure certificate. -/
theorem noncompactMomentClosure_first_return :
    noncompactMomentClosure noncompactCoefficient = noncompactCoefficient := by
  funext m
  exact noncompact_reproducing_coefficient m

theorem compactMomentClosure_first_return :
    compactMomentClosure compactCoefficient = compactCoefficient := by
  funext m
  exact compact_reproducing_coefficient m

/-- Iteration uses the returned coefficients as the next input; the first
return above discharges the base fixed-point equation internally. -/
theorem noncompactMomentClosure_recursion (n : ℕ) :
    noncompactMomentClosure^[n] noncompactCoefficient = noncompactCoefficient :=
  Function.iterate_fixed noncompactMomentClosure_first_return n

theorem compactMomentClosure_recursion (n : ℕ) :
    compactMomentClosure^[n] compactCoefficient = compactCoefficient :=
  Function.iterate_fixed compactMomentClosure_first_return n

/-- Reconstruct the compact kernel after a nonempty number of actual reduced
compositions. No independently supplied closure operator or witness is used. -/
noncomputable def compactMomentReturnedKernel (n : ℕ) (z w : CompactChart) : ℂ :=
  ∑ m : Fin 4,
    (((compactMomentClosure^[n + 1] compactCoefficient) m : ℝ) : ℂ) *
      chartOverlap z w ^ m.val

theorem compactMomentReturnedKernel_eq (n : ℕ) (z w : CompactChart) :
    compactMomentReturnedKernel n z w = signedKernel 1 z w := by
  unfold compactMomentReturnedKernel
  rw [compactMomentClosure_recursion]
  simpa only [compact_reproducing_coefficient] using compact_reduced_reproduction z w

theorem compactMomentReturnedKernel_constant (n : ℕ) :
    compactMomentReturnedKernel n (0, 0) (0, 0) = 1 := by
  rw [compactMomentReturnedKernel_eq]
  norm_num [signedKernel, chartOverlap]

/-- The complete noncompact reconstruction after every pass. The convergence
condition is the existing kernel expansion domain, not a rootwise premise. -/
theorem noncompactMomentClosure_reconstruction (n : ℕ) (z w : CompactChart)
    (hu : ‖chartOverlap z w‖ < 1) :
    HasSum (fun m : ℕ =>
      (((noncompactMomentClosure^[n + 1] noncompactCoefficient) m : ℝ) : ℂ) *
        chartOverlap z w ^ m) (signedKernel (-1) z w) := by
  rw [noncompactMomentClosure_recursion]
  simpa only [noncompact_reproducing_coefficient] using noncompact_reduced_reproduction z w hu

-- Regression: composition calculates from its input; it does not reset it.
example : noncompactMomentClosure (fun _ => 2) 0 = 4 := by
  norm_num [noncompactMomentClosure, angular_moment, noncompact_radial_moment]

example : (noncompactMomentClosure^[2] (fun _ => 2)) 0 = 16 := by
  change noncompactMomentClosure (noncompactMomentClosure (fun _ => 2)) 0 = 16
  norm_num [noncompactMomentClosure, angular_moment, noncompact_radial_moment]

example : compactMomentClosure (fun _ => 2) 0 = 4 := by
  norm_num [compactMomentClosure, angular_moment, compact_radial_moment]

example : (compactMomentClosure^[2] (fun _ => 2)) 0 = 16 := by
  change compactMomentClosure (compactMomentClosure (fun _ => 2)) 0 = 16
  norm_num [compactMomentClosure, angular_moment, compact_radial_moment]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.signedKernel_plus
#print axioms CompactDualSpectrum.signedKernel_minus
#print axioms CompactDualSpectrum.angular_moment
#print axioms CompactDualSpectrum.noncompact_radial_moment
#print axioms CompactDualSpectrum.compact_radial_moment
#print axioms CompactDualSpectrum.noncompact_reproducing_coefficient
#print axioms CompactDualSpectrum.compact_reproducing_coefficient
#print axioms CompactDualSpectrum.noncompact_reduced_reproduction
#print axioms CompactDualSpectrum.compact_reduced_reproduction
#print axioms CompactDualSpectrum.noncompactMomentClosure_first_return
#print axioms CompactDualSpectrum.compactMomentClosure_first_return
#print axioms CompactDualSpectrum.noncompactMomentClosure_recursion
#print axioms CompactDualSpectrum.compactMomentClosure_recursion
#print axioms CompactDualSpectrum.compactMomentReturnedKernel_eq
#print axioms CompactDualSpectrum.compactMomentReturnedKernel_constant
#print axioms CompactDualSpectrum.noncompactMomentClosure_reconstruction

#print axioms CompactDualSpectrum.noncompact_section_multiplier
#print axioms CompactDualSpectrum.compact_section_multiplier
#print axioms CompactDualSpectrum.noncompactSectionMomentAction_first_return
#print axioms CompactDualSpectrum.compactSectionMomentAction_first_return
#print axioms CompactDualSpectrum.noncompactSectionMomentAction_recursion
#print axioms CompactDualSpectrum.compactSectionMomentAction_recursion
