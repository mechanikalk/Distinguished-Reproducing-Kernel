import HilbertPolya.NoncompactChristoffelDarboux

/-!
Finite endpoint moment--derivative identities and positive residue ratios.

The linear moment identity and the confluent Green identity eliminate the
preceding endpoint value, giving `-μ * moment * endpointDerivative = rankNorm`.
The quotient `moment / endpointDerivative` is real and positive at each root.
This module proves that exact algebraic ratio; it does not identify the quotient
with an operator resolvent or assert an infinite spectral limit.
-/

noncomputable section
namespace HilbertPolya.NoncompactSpectralResidues

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactChristoffelDarboux

/-- The endpoint value cancels between the linear moment and energy identities. -/
theorem boundary_root_moment_derivative_energy (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    -μ*projectorMomentSum N (projectorResponse μ)*responseDerivative μ (N+1) =
      (rankNorm N (projectorResponse μ) : ℂ) := by
  have he := boundary_root_derivative_energy N μ hz
  have hm := boundary_zero_moment N μ hz
  change edgeWeight N*projectorResponse μ N+
    μ*projectorMomentSum N (projectorResponse μ) = 0 at hm
  have hsub : edgeWeight N*projectorResponse μ N =
      -μ*projectorMomentSum N (projectorResponse μ) := by
    linear_combination hm
  rw [← hsub]
  exact he

/-- The finite rank-weighted moment is real whenever the parameter is real. -/
theorem projectorMomentSum_real_of_im_zero (N : ℕ) (μ : ℂ) (hμ : μ.im = 0) :
    (projectorMomentSum N (projectorResponse μ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold projectorMomentSum
  simp only [map_sum, map_mul, map_add, map_natCast, map_one]
  apply sum_congr rfl
  intro d _
  rw [← Complex.star_def, projectorResponse_real μ hμ d]

theorem boundary_root_moment_real (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (projectorMomentSum N (projectorResponse μ)).im = 0 :=
  projectorMomentSum_real_of_im_zero N μ
    (negative_region_of_projectorResponse_zero N μ hz).1

/-- Real scalar form of the endpoint-free energy identity. -/
theorem boundary_root_moment_derivative_re (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (-μ.re)*(projectorMomentSum N (projectorResponse μ)).re*
        (responseDerivative μ (N+1)).re = rankNorm N (projectorResponse μ) := by
  have h := congrArg Complex.re (boundary_root_moment_derivative_energy N μ hz)
  have hμi := (negative_region_of_projectorResponse_zero N μ hz).1
  have hmi := boundary_root_moment_real N μ hz
  have hdi := boundary_root_derivative_real N μ hz
  simpa [Complex.mul_re, Complex.mul_im, hμi, hmi, hdi] using h

/-- The moment and the endpoint slope have strictly positive real product. -/
theorem boundary_root_moment_derivative_product_pos (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (projectorMomentSum N (projectorResponse μ)*responseDerivative μ (N+1)).im = 0 ∧
      0 < (projectorMomentSum N (projectorResponse μ)*responseDerivative μ (N+1)).re := by
  have hμr := (negative_region_of_projectorResponse_zero N μ hz).2
  have hmi := boundary_root_moment_real N μ hz
  have hdi := boundary_root_derivative_real N μ hz
  refine ⟨by simp [Complex.mul_im, hmi, hdi], ?_⟩
  have hre := boundary_root_moment_derivative_re N μ hz
  have hneg_mu : 0 < -μ.re := by linarith
  have hprod : (-μ.re)*
      (projectorMomentSum N (projectorResponse μ)*responseDerivative μ (N+1)).re =
      rankNorm N (projectorResponse μ) := by
    simpa [Complex.mul_re, hmi, hdi, mul_assoc] using hre
  exact pos_of_mul_pos_right (by rw [hprod]; exact response_rankNorm_pos N μ)
    (le_of_lt hneg_mu)

/-- The finite ratio that occurs in a simple-pole residue formula is positive.
No operator-resolvent interpretation is assumed in this statement. -/
theorem boundary_root_residue_ratio_pos (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1)).im = 0 ∧
      0 < (projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1)).re := by
  have hmi := boundary_root_moment_real N μ hz
  have hdi := boundary_root_derivative_real N μ hz
  have hprod := (boundary_root_moment_derivative_product_pos N μ hz).2
  simp only [Complex.mul_re, hmi, hdi, mul_zero, sub_zero] at hprod
  have hm_eq : projectorMomentSum N (projectorResponse μ) =
      ((projectorMomentSum N (projectorResponse μ)).re : ℂ) := by
    apply Complex.ext <;> simp [hmi]
  have hd_eq : responseDerivative μ (N+1) =
      ((responseDerivative μ (N+1)).re : ℂ) := by
    apply Complex.ext <;> simp [hdi]
  rw [hm_eq, hd_eq, ← Complex.ofReal_div]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact div_pos_iff.mpr (mul_pos_iff.mp hprod)

/-- Exact norm expression for the finite residue ratio. -/
theorem boundary_root_residue_ratio_eq (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1) =
      (-μ)*(projectorMomentSum N (projectorResponse μ))^2 /
        (rankNorm N (projectorResponse μ) : ℂ) := by
  have he := boundary_root_moment_derivative_energy N μ hz
  have hd := boundary_root_derivative_ne_zero N μ hz
  have hn : (rankNorm N (projectorResponse μ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (response_rankNorm_pos N μ))
  field_simp [hd, hn]
  linear_combination -(projectorMomentSum N (projectorResponse μ))*he

/-- At a finite endpoint root in the native `s` coordinate the derivative is
purely imaginary and nonzero, with its exact imaginary coefficient retained. -/
theorem boundary_root_casimir_deriv_purely_imaginary (N : ℕ) (s : ℂ)
    (hz : projectorResponse (casimir s) (N+1) = 0) :
    (deriv (fun z : ℂ => projectorResponse (casimir z) (N+1)) s).re = 0 ∧
      (deriv (fun z : ℂ => projectorResponse (casimir z) (N+1)) s).im =
        8*s.im*(responseDerivative (casimir s) (N+1)).re ∧
      (deriv (fun z : ℂ => projectorResponse (casimir z) (N+1)) s).im ≠ 0 := by
  obtain ⟨hsre, hsim, _, _, _, _⟩ :=
    critical_line_of_projectorResponse_zero true N s hz
  have hdi := boundary_root_derivative_real N (casimir s) hz
  rw [deriv_projectorResponse_casimir]
  have hre : (responseDerivative (casimir s) (N+1)*(8*s-4)).re = 0 := by
    norm_num [Complex.mul_re, hdi, hsre]
  have him : (responseDerivative (casimir s) (N+1)*(8*s-4)).im =
      8*s.im*(responseDerivative (casimir s) (N+1)).re := by
    simp [Complex.mul_im, hdi, mul_comm, mul_assoc]
  refine ⟨hre, him, ?_⟩
  rw [him]
  apply mul_ne_zero (mul_ne_zero (by norm_num) hsim)
  intro hdr
  exact boundary_root_derivative_ne_zero N (casimir s) hz (Complex.ext hdr hdi)

end HilbertPolya.NoncompactSpectralResidues
