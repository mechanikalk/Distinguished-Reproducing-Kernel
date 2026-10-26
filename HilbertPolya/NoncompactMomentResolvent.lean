import HilbertPolya.NoncompactSpectralResidues
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
The finite moment quotient and its actual simple-pole coefficient.

The derivative and positive-ratio theorems give a punctured limit of the
quotient itself, not merely an algebraic candidate for a residue. The same
quotient is related to an explicit solution of the constant-forcing recurrence
with zero endpoint. No infinite spectral or arithmetic identification is made.
-/

noncomputable section
namespace HilbertPolya.NoncompactMomentResolvent

open Finset Filter
open scoped Topology
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactChristoffelDarboux
open HilbertPolya.NoncompactSpectralResidues

/-- The rank-weighted linear moment divided by the finite endpoint value. -/
def momentQuotient (N : ℕ) (μ : ℂ) : ℂ :=
  projectorMomentSum N (projectorResponse μ) / projectorResponse μ (N+1)

@[fun_prop] theorem responseMoment_differentiable (N : ℕ) :
    Differentiable ℂ (fun μ : ℂ => projectorMomentSum N (projectorResponse μ)) := by
  unfold projectorMomentSum
  fun_prop

theorem responseMoment_continuous (N : ℕ) :
    Continuous (fun μ : ℂ => projectorMomentSum N (projectorResponse μ)) :=
  (responseMoment_differentiable N).continuous

/-- A simple zero of the denominator gives the exact punctured quotient limit. -/
theorem simple_zero_quotient_limit {f g : ℂ → ℂ} {μ f' : ℂ}
    (hf : HasDerivAt f f' μ) (hg : ContinuousAt g μ)
    (hz : f μ = 0) (hd : f' ≠ 0) :
    Tendsto (fun z => (z-μ)*(g z/f z)) (𝓝[≠] μ) (𝓝 (g μ/f')) := by
  have hn : Tendsto g (𝓝[≠] μ) (𝓝 (g μ)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  have h := hn.div hf.tendsto_slope hd
  change Tendsto (fun z => g z / slope f μ z) (𝓝[≠] μ) (𝓝 (g μ/f')) at h
  simpa [slope_def_field, hz, div_eq_mul_inv, mul_comm, mul_left_comm,
    mul_assoc] using h

/-- This is the actual simple-pole coefficient of the finite moment quotient. -/
theorem boundary_root_momentQuotient_residue (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    Tendsto (fun z => (z-μ)*momentQuotient N z) (𝓝[≠] μ)
      (𝓝 (projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1))) := by
  exact simple_zero_quotient_limit (hasDerivAt_projectorResponse μ (N+1))
    (responseMoment_continuous N).continuousAt hz
    (boundary_root_derivative_ne_zero N μ hz)

/-- Every finite endpoint root has a strictly positive real residue coefficient
in the Casimir variable `μ`. -/
theorem boundary_root_positive_residue (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun z => (z-μ)*momentQuotient N z) (𝓝[≠] μ) (𝓝 (ρ : ℂ)) := by
  obtain ⟨hi, hp⟩ := boundary_root_residue_ratio_pos N μ hz
  refine ⟨(projectorMomentSum N (projectorResponse μ)/
    responseDerivative μ (N+1)).re, hp, ?_⟩
  have he : projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1) =
      (((projectorMomentSum N (projectorResponse μ)/
        responseDerivative μ (N+1)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hi]
  rw [← he]
  exact boundary_root_momentQuotient_residue N μ hz

/-- The native `s` coordinate introduces its chain-rule factor into the actual
residue. Positivity of the `μ` residue does not assert positivity in `s`. -/
theorem boundary_root_casimir_momentQuotient_residue (N : ℕ) (s : ℂ)
    (hz : projectorResponse (casimir s) (N+1) = 0) :
    Tendsto (fun z => (z-s)*momentQuotient N (casimir z)) (𝓝[≠] s)
      (𝓝 ((projectorMomentSum N (projectorResponse (casimir s))/
        responseDerivative (casimir s) (N+1))/(8*s-4))) := by
  have h := simple_zero_quotient_limit
    (hasDerivAt_projectorResponse_casimir s (N+1))
    ((responseMoment_continuous N).continuousAt.comp (hasDerivAt_casimir s).continuousAt)
    hz (mul_ne_zero (boundary_root_derivative_ne_zero N (casimir s) hz)
      (casimir_derivative_ne_zero_of_boundary_zero N s hz))
  simpa [momentQuotient, div_div] using h

/-- Explicit solution of the constant-forcing recurrence with zero endpoint,
away from the zero parameter and the finite endpoint roots. -/
def forcedResponse (N : ℕ) (μ : ℂ) (d : ℕ) : ℂ :=
  (1-projectorResponse μ d/projectorResponse μ (N+1))/μ

theorem forcedResponse_endpoint (N : ℕ) (μ : ℂ)
    (he : projectorResponse μ (N+1) ≠ 0) :
    forcedResponse N μ (N+1) = 0 := by
  simp [forcedResponse, he]

/-- The equation is exact at each finite index; together with the zero endpoint
it gives the usual finite zero-endpoint forced recurrence. -/
theorem forcedResponse_equation (N d : ℕ) (μ : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N+1) ≠ 0) :
    μ*forcedResponse N μ d-coefficient (forcedResponse N μ) d = 1 := by
  have hr := projectorResponse_recurrence μ d
  unfold coefficient at hr ⊢
  unfold forcedResponse
  field_simp [hμ, he]
  linear_combination hr

/-- Scalar resolvent-style pairing identity, retaining the exact finite rank
weight. This statement does not assume a matrix inverse or a spectral limit. -/
theorem momentQuotient_eq_forcedResponse_pairing (N : ℕ) (μ : ℂ) (hμ : μ ≠ 0) :
    momentQuotient N μ = projectorMomentSum N (fun _ => 1)-
      μ*projectorMomentSum N (forcedResponse N μ) := by
  unfold momentQuotient projectorMomentSum
  rw [sum_div, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold forcedResponse
  rw [mul_left_comm μ, mul_div_cancel₀ _ hμ]
  ring

end HilbertPolya.NoncompactMomentResolvent
