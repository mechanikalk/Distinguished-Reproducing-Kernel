import HilbertPolya.NoncompactMomentBounds
import HilbertPolya.NoncompactMomentResolvent

/-!
The native finite moment quotient: conjugate Green identities, half-plane
signs and complex differentiability. The signed resolvent convention is
`(μ I - A)u = 1`. All results concern the explicitly defined finite recurrence.
-/

noncomputable section
namespace HilbertPolya.NoncompactResolventHerglotz

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.NoncompactRadialIdentification
open HilbertPolya.NoncompactChristoffelDarboux
open HilbertPolya.NoncompactMomentBounds
open HilbertPolya.NoncompactSpectralResidues
open HilbertPolya.NoncompactMomentResolvent

/-- The exact real scalar formula for a finite endpoint residue. -/
theorem boundary_root_residue_ratio_re_eq (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1)).re =
      (-μ.re)*(projectorMomentSum N (projectorResponse μ)).re^2 /
        rankNorm N (projectorResponse μ) := by
  have heq := congrArg Complex.re (boundary_root_residue_ratio_eq N μ hz)
  have hμi := (negative_region_of_projectorResponse_zero N μ hz).1
  have hmi := boundary_root_moment_real N μ hz
  simpa [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im, pow_two,
    hμi, hmi] using heq

/-- Cauchy--Schwarz bounds each positive finite endpoint residue from above. -/
theorem boundary_root_residue_ratio_bounds (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    0 < (projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1)).re ∧
      (projectorMomentSum N (projectorResponse μ)/responseDerivative μ (N+1)).re ≤
        (-μ.re)*(projectorWeight N).re := by
  refine ⟨(boundary_root_residue_ratio_pos N μ hz).2, ?_⟩
  rw [boundary_root_residue_ratio_re_eq N μ hz]
  have hcs := projectorMomentSum_re_sq_le N (projectorResponse μ)
  have hpos := response_rankNorm_pos N μ
  have hμr := (negative_region_of_projectorResponse_zero N μ hz).2
  have hneg : 0 ≤ -μ.re := by linarith
  rw [div_le_iff₀ hpos]
  calc
    (-μ.re)*(projectorMomentSum N (projectorResponse μ)).re^2 ≤
        (-μ.re)*((projectorWeight N).re*rankNorm N (projectorResponse μ)) :=
      mul_le_mul_of_nonneg_left hcs hneg
    _ = _ := by ring

/-- The one-dimensional truncation attains the residue upper bound exactly. -/
theorem boundary_root_residue_ratio_zero_attained :
    projectorMomentSum 0 (projectorResponse (-6))/responseDerivative (-6) 1 = 6 ∧
      (projectorMomentSum 0 (projectorResponse (-6))/responseDerivative (-6) 1).re =
        (-((-6 : ℂ).re))*(projectorWeight 0).re := by
  norm_num [projectorMomentSum, responseDerivative_one, projectorWeight]

/-- Green pairing for the exact forced equation `(μ I-A)u=1`, retaining the
endpoint term for an arbitrary comparison parameter `ν`. -/
theorem forcedResponse_green_identity (N : ℕ) (μ ν : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N+1) ≠ 0) :
    (μ-ν)*rankBilinear N (projectorResponse ν) (forcedResponse N μ)-
        projectorMomentSum N (projectorResponse ν) =
      -edgeWeight N*projectorResponse ν (N+1)*forcedResponse N μ N := by
  calc
    _ = ∑ d ∈ range (N+1), ((d : ℂ)+1)*
        (projectorResponse ν d*coefficient (forcedResponse N μ) d-
          coefficient (projectorResponse ν) d*forcedResponse N μ d) := by
      unfold rankBilinear projectorMomentSum
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro d _
      have hfe := forcedResponse_equation N d μ hμ he
      have hcoef : coefficient (forcedResponse N μ) d = μ*forcedResponse N μ d-1 := by
        linear_combination -hfe
      rw [hcoef, projectorResponse_recurrence ν d]
      ring
    _ = _ := by
      rw [lagrange_identity, forcedResponse_endpoint N μ he]
      ring

/-- The endpoint term disappears when the comparison channel is a boundary
root, giving its exact pairing with the finite forced response. -/
theorem forcedResponse_pairing_at_boundary_root (N : ℕ) (μ ν : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N+1) ≠ 0)
    (hν : projectorResponse ν (N+1) = 0) :
    (μ-ν)*rankBilinear N (projectorResponse ν) (forcedResponse N μ) =
      projectorMomentSum N (projectorResponse ν) := by
  have hg := forcedResponse_green_identity N μ ν hμ he
  rw [hν, mul_zero, zero_mul] at hg
  exact sub_eq_zero.mp hg

/-- The divided pairing uses the resolvent convention `(μ I-A)⁻¹`;
regularity at `μ` and the boundary root at `ν` supply `μ ≠ ν`. -/
theorem forcedResponse_pairing_eq_div (N : ℕ) (μ ν : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N+1) ≠ 0)
    (hν : projectorResponse ν (N+1) = 0) :
    rankBilinear N (projectorResponse ν) (forcedResponse N μ) =
      projectorMomentSum N (projectorResponse ν)/(μ-ν) := by
  have hne : μ-ν ≠ 0 := by
    intro h
    apply he
    rw [sub_eq_zero.mp h]
    exact hν
  apply (eq_div_iff hne).mpr
  simpa [mul_comm] using forcedResponse_pairing_at_boundary_root N μ ν hμ he hν

/-- The conjugate bilinear pairing is the positive Hermitian rank norm. -/
theorem rankBilinear_conj_self (N : ℕ) (μ : ℂ) :
    rankBilinear N (projectorResponse μ) (projectorResponse (star μ)) =
      (rankNorm N (projectorResponse μ) : ℂ) := by
  unfold rankBilinear rankNorm
  push_cast
  apply sum_congr rfl
  intro d _
  rw [projectorResponse_conj, Complex.normSq_eq_conj_mul_self]
  change _ = _ * (star (projectorResponse μ d) * projectorResponse μ d)
  ring

/-- Eliminating the preceding endpoint gives the conjugate Green identity.
The orientation is `μ - star μ`, consistent with the positive imaginary part. -/
theorem conj_endpoint_moment_identity (N : ℕ) (μ : ℂ) :
    (μ-star μ)*(rankNorm N (projectorResponse μ) : ℂ) =
      star (projectorResponse μ (N+1))*(μ*projectorMomentSum N (projectorResponse μ))-
        projectorResponse μ (N+1)*star (μ*projectorMomentSum N (projectorResponse μ)) := by
  have hcd := christoffel_darboux N μ (star μ)
  rw [rankBilinear_conj_self] at hcd
  simp only [projectorResponse_conj] at hcd
  have hm := mu_mul_projectorMomentSum N μ
  change μ*projectorMomentSum N (projectorResponse μ) =
    edgeWeight N*(projectorResponse μ (N+1)-projectorResponse μ N) at hm
  have hN : edgeWeight N*projectorResponse μ N =
      edgeWeight N*projectorResponse μ (N+1)-
        μ*projectorMomentSum N (projectorResponse μ) := by
    linear_combination hm
  have hNconj : edgeWeight N*star (projectorResponse μ N) =
      edgeWeight N*star (projectorResponse μ (N+1))-
        star (μ*projectorMomentSum N (projectorResponse μ)) := by
    have hc := congrArg star hN
    have hew : star (edgeWeight N) = edgeWeight N := by simp [edgeWeight]
    simpa only [star_sub, star_mul, hew, mul_comm] using hc
  calc
    (μ-star μ)*(rankNorm N (projectorResponse μ) : ℂ) =
        projectorResponse μ (N+1)*(edgeWeight N*star (projectorResponse μ N))-
          (edgeWeight N*projectorResponse μ N)*star (projectorResponse μ (N+1)) := by
      linear_combination -hcd
    _ = _ := by rw [hN, hNconj]; ring

/-- Imaginary part of the exact conjugate Green identity, including at roots. -/
theorem herglotz_numerator_im (N : ℕ) (μ : ℂ) :
    (star (projectorResponse μ (N+1))*(μ*projectorMomentSum N (projectorResponse μ))).im =
      μ.im*rankNorm N (projectorResponse μ) := by
  have h := congrArg Complex.im (conj_endpoint_moment_identity N μ)
  simp [Complex.mul_im, Complex.mul_re] at h ⊢
  linarith

/-- Quotient identity in Lean's totalized division. Its analytic interpretation
is at regular parameters; off the real axis the endpoint is always nonzero. -/
theorem mu_mul_momentQuotient_im (N : ℕ) (μ : ℂ) :
    (μ*momentQuotient N μ).im =
      μ.im*rankNorm N (projectorResponse μ) /
        Complex.normSq (projectorResponse μ (N+1)) := by
  unfold momentQuotient
  rw [← mul_div_assoc, Complex.div_im]
  have hnum := herglotz_numerator_im N μ
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hnum
  rw [← hnum]
  simp only [Complex.mul_im]
  ring

/-- No nonreal parameter is a pole of the finite quotient. -/
theorem endpoint_ne_zero_of_im_ne_zero (N : ℕ) (μ : ℂ) (him : μ.im ≠ 0) :
    projectorResponse μ (N+1) ≠ 0 := by
  intro hz
  exact him (negative_region_of_projectorResponse_zero N μ hz).1

/-- The imaginary part has the same strict sign as the spectral coordinate. -/
theorem mu_mul_momentQuotient_im_mul_im_pos (N : ℕ) (μ : ℂ) (him : μ.im ≠ 0) :
    0 < μ.im*(μ*momentQuotient N μ).im := by
  rw [mu_mul_momentQuotient_im]
  have hd : 0 < Complex.normSq (projectorResponse μ (N+1)) :=
    Complex.normSq_pos.mpr (endpoint_ne_zero_of_im_ne_zero N μ him)
  have h : μ.im*(μ.im*rankNorm N (projectorResponse μ) /
      Complex.normSq (projectorResponse μ (N+1))) =
      μ.im^2*rankNorm N (projectorResponse μ) /
        Complex.normSq (projectorResponse μ (N+1)) := by ring
  rw [h]
  exact div_pos (mul_pos (sq_pos_of_ne_zero him) (response_rankNorm_pos N μ)) hd

/-- The positive half-plane is preserved strictly by `μ R_N(μ)`. -/
theorem mu_mul_momentQuotient_upper_half_plane (N : ℕ) (μ : ℂ) (him : 0 < μ.im) :
    0 < (μ*momentQuotient N μ).im := by
  exact pos_of_mul_pos_right
    (mu_mul_momentQuotient_im_mul_im_pos N μ (ne_of_gt him)) (le_of_lt him)

/-- The negative half-plane is preserved strictly by `μ R_N(μ)`. -/
theorem mu_mul_momentQuotient_lower_half_plane (N : ℕ) (μ : ℂ) (him : μ.im < 0) :
    (μ*momentQuotient N μ).im < 0 := by
  have h := mu_mul_momentQuotient_im_mul_im_pos N μ (ne_of_lt him)
  nlinarith

/-- Complex differentiability follows from the actual numerator and endpoint. -/
theorem momentQuotient_differentiableAt (N : ℕ) (μ : ℂ)
    (he : projectorResponse μ (N+1) ≠ 0) :
    DifferentiableAt ℂ (momentQuotient N) μ := by
  exact (responseMoment_differentiable N μ).div
    (projectorResponse_differentiable (N+1) μ) he

/-- The finite quotient is holomorphic off the real axis. -/
theorem momentQuotient_differentiableOn_nonreal (N : ℕ) :
    DifferentiableOn ℂ (momentQuotient N) {μ : ℂ | μ.im ≠ 0} := by
  intro μ hμ
  exact (momentQuotient_differentiableAt N μ
    (endpoint_ne_zero_of_im_ne_zero N μ hμ)).differentiableWithinAt

/-- The Herglotz function is holomorphic off the real axis. -/
theorem mu_mul_momentQuotient_differentiableOn_nonreal (N : ℕ) :
    DifferentiableOn ℂ (fun μ : ℂ => μ*momentQuotient N μ) {μ : ℂ | μ.im ≠ 0} := by
  exact differentiableOn_id.mul (momentQuotient_differentiableOn_nonreal N)

/-- The forced equation paired with itself in the native rank metric. -/
theorem forcedResponse_energy_identity (N : ℕ) (μ : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    μ * (rankNorm N (forcedResponse N μ) : ℂ) +
        (differenceEnergy N (forcedResponse N μ) : ℂ) =
      star (projectorMomentSum N (forcedResponse N μ)) := by
  have hpair : μ * (rankNorm N (forcedResponse N μ) : ℂ) -
      quadratic N (forcedResponse N μ) =
      star (projectorMomentSum N (forcedResponse N μ)) := by
    unfold rankNorm quadratic projectorMomentSum
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    simp only [star_sum, star_mul, star_add, star_natCast, star_one]
    apply sum_congr rfl
    intro d _
    rw [Complex.normSq_eq_conj_mul_self]
    have hf := forcedResponse_equation N d μ hμ he
    change μ * (((d : ℂ) + 1) *
        (star (forcedResponse N μ d) * forcedResponse N μ d)) -
        star (forcedResponse N μ d) * ((d : ℂ) + 1) *
          coefficient (forcedResponse N μ) d =
      star (forcedResponse N μ d) * ((d : ℂ) + 1)
    linear_combination (star (forcedResponse N μ d) * ((d : ℂ) + 1)) * hf
  rw [quadratic_eq_neg_energy N (forcedResponse N μ)
    (forcedResponse_endpoint N μ he)] at hpair
  simpa only [sub_neg_eq_add] using hpair

/-- The quotient imaginary part is the negative forcing energy times Im μ. -/
theorem momentQuotient_im_eq_neg_energy (N : ℕ) (μ : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    (momentQuotient N μ).im =
      -μ.im * differenceEnergy N (forcedResponse N μ) := by
  have henergy := congrArg star (forcedResponse_energy_identity N μ hμ he)
  simp at henergy
  rw [momentQuotient_eq_forcedResponse_pairing N μ hμ, ← henergy]
  simp [projectorMomentSum, Complex.mul_im, Complex.mul_re, Complex.im_sum]
  ring

/-- Constant nonzero forcing prevents the finite solution from vanishing. -/
theorem forcedResponse_nonzero (N : ℕ) (μ : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    ∃ d ≤ N, forcedResponse N μ d ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h 0 (Nat.zero_le N)
  have h1 : forcedResponse N μ 1 = 0 := by
    by_cases hn : 1 ≤ N
    · exact h 1 hn
    · have hn0 : N = 0 := by omega
      simpa [hn0] using forcedResponse_endpoint N μ he
  have hf := forcedResponse_equation N 0 μ hμ he
  simp [coefficient, h0, h1] at hf

/-- The zero-endpoint forced solution has strictly positive edge energy. -/
theorem forcedResponse_energy_pos (N : ℕ) (μ : ℂ) (hμ : μ ≠ 0)
    (he : projectorResponse μ (N + 1) ≠ 0) :
    0 < differenceEnergy N (forcedResponse N μ) := by
  exact lt_of_le_of_lt (rankNorm_nonneg N (forcedResponse N μ))
    (norm_lt_energy N (forcedResponse N μ) (forcedResponse_endpoint N μ he)
      (forcedResponse_nonzero N μ hμ he))

/-- The quotient itself has the opposite strict half-plane sign. -/
theorem momentQuotient_im_mul_im_neg (N : ℕ) (μ : ℂ) (him : μ.im ≠ 0) :
    μ.im * (momentQuotient N μ).im < 0 := by
  have hμ : μ ≠ 0 := by
    intro hz
    exact him (by simp [hz])
  have he : projectorResponse μ (N + 1) ≠ 0 := by
    intro hz
    exact him (negative_region_of_projectorResponse_zero N μ hz).1
  rw [momentQuotient_im_eq_neg_energy N μ hμ he]
  have hp := forcedResponse_energy_pos N μ hμ he
  have hs : 0 < μ.im ^ 2 := sq_pos_of_ne_zero him
  nlinarith [mul_pos hs hp]

end HilbertPolya.NoncompactResolventHerglotz
