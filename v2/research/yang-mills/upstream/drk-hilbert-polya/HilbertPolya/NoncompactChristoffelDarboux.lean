import HilbertPolya.NoncompactBoundaryZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
The finite Green identity and Christoffel--Darboux identity for the normalized
noncompact projector response. Differentiating in the Casimir parameter gives
the confluent identity and simplicity of every finite zero-endpoint root.

All sums are finite. These identities require no arithmetic matching assumption
and assert neither an infinite spectral limit nor arithmetic-zero identification.
-/

noncomputable section
namespace HilbertPolya.NoncompactChristoffelDarboux

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros

/-- The endpoint edge weight in the discrete Green identity. -/
def edgeWeight (N : ℕ) : ℂ := ((N : ℂ)+1)*(N+2)*(N+3)

/-- Bilinear rank pairing of two finite projector response sequences. -/
def rankBilinear (N : ℕ) (u v : ℕ → ℂ) : ℂ :=
  ∑ d ∈ range (N+1), ((d : ℂ)+1)*u d*v d

/-- The finite discrete Green identity, with the endpoint orientation retained. -/
theorem lagrange_identity (N : ℕ) (u v : ℕ → ℂ) :
    (∑ d ∈ range (N+1), ((d : ℂ)+1)*
      (u d*coefficient v d-coefficient u d*v d)) =
      edgeWeight N*(u N*v (N+1)-u (N+1)*v N) := by
  induction N with
  | zero => simp [coefficient, edgeWeight]; ring
  | succ N ih =>
    rw [sum_range_succ, ih]
    unfold coefficient edgeWeight
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- Christoffel--Darboux for arbitrary complex Casimir parameters. -/
theorem christoffel_darboux (N : ℕ) (μ ν : ℂ) :
    (ν-μ)*rankBilinear N (projectorResponse μ) (projectorResponse ν) =
      edgeWeight N*(projectorResponse μ N*projectorResponse ν (N+1)-
        projectorResponse μ (N+1)*projectorResponse ν N) := by
  rw [← lagrange_identity]
  unfold rankBilinear
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [projectorResponse_recurrence, projectorResponse_recurrence]
  ring

/-- Distinct roots of the same finite endpoint condition are rank-orthogonal. -/
theorem boundary_roots_bilinear_orthogonal (N : ℕ) (μ ν : ℂ)
    (hμ : projectorResponse μ (N+1) = 0)
    (hν : projectorResponse ν (N+1) = 0) (hne : μ ≠ ν) :
    rankBilinear N (projectorResponse μ) (projectorResponse ν) = 0 := by
  have h := christoffel_darboux N μ ν
  rw [hμ, hν] at h
  simp only [mul_zero, zero_mul, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm)

/-- The normalized response respects complex conjugation in its parameter. -/
theorem projectorResponse_conj (μ : ℂ) (d : ℕ) :
    projectorResponse (star μ) d = star (projectorResponse μ d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp
    | succ d =>
      cases d with
      | zero => simp [projectorResponse_one]
      | succ d =>
        rw [show d+1+1=d+2 by omega, projectorResponse_succ_succ,
          projectorResponse_succ_succ, ih (d+1) (by omega), ih d (by omega)]
        simp

/-- Real Casimir parameters have real response coefficients. -/
theorem projectorResponse_real (μ : ℂ) (hμ : μ.im = 0) (d : ℕ) :
    star (projectorResponse μ d) = projectorResponse μ d := by
  rw [← projectorResponse_conj]
  congr 1
  exact Complex.conj_eq_iff_im.mpr hμ

/-- On a real response the bilinear self-pairing is the positive rank norm. -/
theorem rankBilinear_self_eq_rankNorm (N : ℕ) (μ : ℂ) (hμ : μ.im = 0) :
    rankBilinear N (projectorResponse μ) (projectorResponse μ) =
      (rankNorm N (projectorResponse μ) : ℂ) := by
  unfold rankBilinear rankNorm
  push_cast
  apply sum_congr rfl
  intro d _
  rw [Complex.normSq_eq_conj_mul_self]
  change _ = _ * (star (projectorResponse μ d) * projectorResponse μ d)
  rw [projectorResponse_real μ hμ]
  ring

/-- The normalized response makes this finite energy strictly positive. -/
theorem response_rankNorm_pos (N : ℕ) (μ : ℂ) :
    0 < rankNorm N (projectorResponse μ) :=
  rankNorm_pos N (projectorResponse μ) (projectorResponse_nonzero_witness N μ)

/-- Orthogonality in the Hermitian rank metric follows from the real-root theorem. -/
theorem boundary_roots_hermitian_orthogonal (N : ℕ) (μ ν : ℂ)
    (hμ : projectorResponse μ (N+1) = 0)
    (hν : projectorResponse ν (N+1) = 0) (hne : μ ≠ ν) :
    (∑ d ∈ range (N+1), ((d : ℂ)+1)*
      star (projectorResponse μ d)*projectorResponse ν d) = 0 := by
  have hr := (negative_region_of_projectorResponse_zero N μ hμ).1
  simp_rw [projectorResponse_real μ hr]
  exact boundary_roots_bilinear_orthogonal N μ ν hμ hν hne

/-- Each finite response coefficient is complex differentiable everywhere. -/
@[fun_prop] theorem projectorResponse_differentiable (d : ℕ) :
    Differentiable ℂ (fun μ : ℂ => projectorResponse μ d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp only [projectorResponse_zero]; fun_prop
    | succ d =>
      cases d with
      | zero =>
        change Differentiable ℂ (fun μ : ℂ => (6+μ)/6)
        fun_prop
      | succ d =>
        have h0 := ih d (by omega)
        have h1 := ih (d+1) (by omega)
        simp only [show d+1+1=d+2 by omega, projectorResponse_succ_succ]
        fun_prop

/-- Parameter derivative of the finite normalized response. -/
def responseDerivative (μ : ℂ) (d : ℕ) : ℂ :=
  deriv (fun z : ℂ => projectorResponse z d) μ

theorem hasDerivAt_projectorResponse (μ : ℂ) (d : ℕ) :
    HasDerivAt (fun z : ℂ => projectorResponse z d) (responseDerivative μ d) μ :=
  (projectorResponse_differentiable d μ).hasDerivAt

@[simp] theorem responseDerivative_zero (μ : ℂ) :
    responseDerivative μ 0 = 0 := by
  simp [responseDerivative]

theorem responseDerivative_one (μ : ℂ) :
    responseDerivative μ 1 = 1/6 := by
  have h : HasDerivAt (fun z : ℂ => projectorResponse z 1) (1/6) μ := by
    simpa [projectorResponse_one] using
      ((hasDerivAt_id μ).const_add (6 : ℂ)).div_const (6 : ℂ)
  exact (hasDerivAt_projectorResponse μ 1).unique h

/-- Differentiation of the exact recurrence supplies the inhomogeneous term
`v_d`; no separate derivative recurrence is assumed or independently defined. -/
theorem responseDerivative_recurrence (μ : ℂ) (d : ℕ) :
    coefficient (responseDerivative μ) d =
      μ*responseDerivative μ d+projectorResponse μ d := by
  have hl : HasDerivAt (fun z : ℂ => coefficient (projectorResponse z) d)
      (coefficient (responseDerivative μ) d) μ := by
    unfold coefficient
    exact (((hasDerivAt_projectorResponse μ (d-1)).const_mul
      ((d : ℂ)*(d+2))).sub ((hasDerivAt_projectorResponse μ d).const_mul
      ((2*(d : ℂ)+3)*(d+2)))).add
      ((hasDerivAt_projectorResponse μ (d+1)).const_mul ((d+2 : ℂ)*(d+3)))
  have hr := (hasDerivAt_id μ).mul (hasDerivAt_projectorResponse μ d)
  simpa [one_mul, add_comm] using hl.unique
    (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun z => projectorResponse_recurrence z d)))

/-- Explicit derivative recurrence, obtained by solving the differentiated
coefficient identity for its last entry. -/
theorem responseDerivative_succ_succ (μ : ℂ) (d : ℕ) :
    responseDerivative μ (d+2) =
      ((((2*(d : ℂ)+5)*(d+3)+μ)*responseDerivative μ (d+1)+
        projectorResponse μ (d+1)-(d+1)*(d+3)*responseDerivative μ d) /
        ((d+3)*(d+4))) := by
  have h := responseDerivative_recurrence μ (d+1)
  unfold coefficient at h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  have hdenom : ((d : ℂ)+3)*(d+4) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (by omega : d+3 ≠ 0)
    · exact_mod_cast (by omega : d+4 ≠ 0)
  apply (eq_div_iff hdenom).mpr
  linear_combination h

theorem responseDerivative_two (μ : ℂ) :
    responseDerivative μ 2 = (2*μ+21)/72 := by
  rw [responseDerivative_succ_succ μ 0, responseDerivative_zero,
    responseDerivative_one, projectorResponse_one]
  norm_num
  ring

/-- The coincident-parameter identity follows from the finite Green identity
and the differentiated recurrence, without division by `ν-μ` or a limit. -/
theorem christoffel_darboux_confluent (N : ℕ) (μ : ℂ) :
    edgeWeight N*(projectorResponse μ N*responseDerivative μ (N+1)-
      projectorResponse μ (N+1)*responseDerivative μ N) =
      rankBilinear N (projectorResponse μ) (projectorResponse μ) := by
  rw [← lagrange_identity]
  unfold rankBilinear
  apply sum_congr rfl
  intro d _
  rw [responseDerivative_recurrence, projectorResponse_recurrence]
  ring

/-- At a finite endpoint root the confluent Wronskian is the strictly positive
rank energy of the normalized channel. -/
theorem boundary_root_derivative_energy (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    edgeWeight N*projectorResponse μ N*responseDerivative μ (N+1) =
      (rankNorm N (projectorResponse μ) : ℂ) := by
  have h := christoffel_darboux_confluent N μ
  rw [hz, zero_mul, sub_zero, rankBilinear_self_eq_rankNorm N μ
    (negative_region_of_projectorResponse_zero N μ hz).1] at h
  simpa [mul_assoc] using h

/-- Every finite zero-endpoint root is simple in the Casimir parameter. -/
theorem boundary_root_derivative_ne_zero (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    responseDerivative μ (N+1) ≠ 0 := by
  intro hd
  have he := boundary_root_derivative_energy N μ hz
  rw [hd, mul_zero] at he
  have hn : (rankNorm N (projectorResponse μ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (response_rankNorm_pos N μ))
  exact hn he.symm

/-- The endpoint derivative is real at every finite boundary root. -/
theorem boundary_root_derivative_real (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (responseDerivative μ (N+1)).im = 0 := by
  have hr := (negative_region_of_projectorResponse_zero N μ hz).1
  have hvi : (projectorResponse μ N).im = 0 :=
    Complex.conj_eq_iff_im.mp (projectorResponse_real μ hr N)
  have hvr : (projectorResponse μ N).re ≠ 0 := by
    intro h
    exact preceding_value_ne_zero μ N hz (Complex.ext h hvi)
  have he := congrArg Complex.im (boundary_root_derivative_energy N μ hz)
  have hp : (((N : ℝ)+1)*(N+2)*(N+3)) ≠ 0 := ne_of_gt (by positivity)
  have hh : (((N : ℝ)+1)*(N+2)*(N+3))*(projectorResponse μ N).re*
      (responseDerivative μ (N+1)).im = 0 := by
    simpa [edgeWeight, Complex.mul_im, Complex.mul_re, hvi, mul_assoc] using he
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hp hvr)

/-- The boundary value and endpoint derivative have positive product at every
root. This is the sign relation used in an interlacing argument, not a claim
that a global ordering of all roots has already been constructed. -/
theorem boundary_root_derivative_product_pos (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    0 < (projectorResponse μ N*responseDerivative μ (N+1)).re := by
  have he := congrArg Complex.re (boundary_root_derivative_energy N μ hz)
  have hp : (0 : ℝ) < ((N : ℝ)+1)*(N+2)*(N+3) := by positivity
  have hr := response_rankNorm_pos N μ
  have he' : (((N : ℝ)+1)*(N+2)*(N+3))*
      (projectorResponse μ N*responseDerivative μ (N+1)).re =
      rankNorm N (projectorResponse μ) := by
    simpa [edgeWeight, mul_assoc, Complex.mul_re, Complex.mul_im] using he
  exact pos_of_mul_pos_right (by rw [he']; exact hr) (le_of_lt hp)

/-- The endpoint sign product is both real and strictly positive. This is the
local Sturm sign relation; it does not assert an ordering of all roots. -/
theorem boundary_root_derivative_product_real_pos (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    (projectorResponse μ N*responseDerivative μ (N+1)).im = 0 ∧
      0 < (projectorResponse μ N*responseDerivative μ (N+1)).re := by
  refine ⟨?_, boundary_root_derivative_product_pos N μ hz⟩
  have hv : (projectorResponse μ N).im = 0 :=
    Complex.conj_eq_iff_im.mp (projectorResponse_real μ
      (negative_region_of_projectorResponse_zero N μ hz).1 N)
  simp [Complex.mul_im, hv, boundary_root_derivative_real N μ hz]

/-- Derivative of the native quadratic Casimir coordinate. -/
theorem hasDerivAt_casimir (s : ℂ) :
    HasDerivAt casimir (8*s-4) s := by
  unfold casimir
  convert ((hasDerivAt_id s).const_mul (4 : ℂ)).mul
    ((hasDerivAt_id s).sub_const (1 : ℂ)) using 1
  simp only [id_eq]
  ring

/-- The endpoint response differentiated in its native `s` coordinate. -/
theorem hasDerivAt_projectorResponse_casimir (s : ℂ) (d : ℕ) :
    HasDerivAt (fun z : ℂ => projectorResponse (casimir z) d)
      (responseDerivative (casimir s) d*(8*s-4)) s :=
  (hasDerivAt_projectorResponse (casimir s) d).comp s (hasDerivAt_casimir s)

theorem deriv_projectorResponse_casimir (s : ℂ) (d : ℕ) :
    deriv (fun z : ℂ => projectorResponse (casimir z) d) s =
      responseDerivative (casimir s) d*(8*s-4) :=
  (hasDerivAt_projectorResponse_casimir s d).deriv

/-- The Casimir coordinate map is unramified at every finite endpoint root:
its only ramification point has Casimir `-1`, outside the strict root region. -/
theorem casimir_derivative_ne_zero_of_boundary_zero (N : ℕ) (s : ℂ)
    (hz : projectorResponse (casimir s) (N+1) = 0) : 8*s-4 ≠ 0 := by
  intro h
  have hs : s = 1/2 := by linear_combination (1/8 : ℂ)*h
  have hr := (negative_region_of_projectorResponse_zero N (casimir s) hz).2
  rw [hs] at hr
  norm_num [casimir] at hr

/-- Every finite endpoint zero remains simple after the native Casimir
pullback to the complex `s` plane. -/
theorem boundary_root_casimir_derivative_ne_zero (N : ℕ) (s : ℂ)
    (hz : projectorResponse (casimir s) (N+1) = 0) :
    deriv (fun z : ℂ => projectorResponse (casimir z) (N+1)) s ≠ 0 := by
  rw [deriv_projectorResponse_casimir]
  exact mul_ne_zero (boundary_root_derivative_ne_zero N (casimir s) hz)
    (casimir_derivative_ne_zero_of_boundary_zero N s hz)

end HilbertPolya.NoncompactChristoffelDarboux
