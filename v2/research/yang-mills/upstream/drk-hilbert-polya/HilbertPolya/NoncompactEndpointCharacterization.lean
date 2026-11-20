import HilbertPolya.NoncompactBoundaryZeros

/-!
The finite endpoint polynomial is exactly the characteristic condition for the
native finite recurrence. The recurrence is required only at indices `0..N`;
all uniqueness conclusions concern `0..N+1`. No infinite sequence equation,
arithmetic readout identification, or energy-admission premise is used.
-/

noncomputable section
namespace HilbertPolya.NoncompactEndpointCharacterization

open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.ResponseJet
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer

/-- Finite recurrence data are determined by the initial coefficient. -/
theorem finite_recurrence_eq_scaled_response (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (hrec : ∀ d ≤ N, coefficient v d = μ * v d) :
    ∀ d ≤ N + 1, v d = v 0 * projectorResponse μ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdn
    cases d with
    | zero => simp
    | succ d =>
      have hd := ih d (by omega) (by omega)
      have hp := ih (d - 1) (by omega) (by omega)
      have hv := hrec d (by omega)
      have hr := projectorResponse_recurrence μ d
      unfold coefficient at hv hr
      have hh : ((d : ℂ) + 2) * ((d : ℂ) + 3) *
          (v (d + 1) - v 0 * projectorResponse μ (d + 1)) = 0 := by
        linear_combination hv - v 0 * hr - (d : ℂ) * (d + 2) * hp +
          ((2 * (d : ℂ) + 3) * (d + 2) + μ) * hd
      have hn : ((d : ℂ) + 2) * ((d : ℂ) + 3) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (by omega : d + 2 ≠ 0)
        · exact_mod_cast (by omega : d + 3 ≠ 0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

/-- Normalization identifies a solution using only its finite recurrence. -/
theorem finite_recurrence_unique_normalized (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (h0 : v 0 = 1) (hrec : ∀ d ≤ N, coefficient v d = μ * v d) :
    ∀ d ≤ N + 1, v d = projectorResponse μ d := by
  intro d hd
  simpa [h0] using finite_recurrence_eq_scaled_response N μ v hrec d hd

/-- A nonzero solution of the finite recurrence cannot vanish at index zero. -/
theorem initial_ne_zero_of_finite_recurrence (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (hrec : ∀ d ≤ N, coefficient v d = μ * v d)
    (hv : ∃ d ≤ N, v d ≠ 0) : v 0 ≠ 0 := by
  intro h0
  obtain ⟨d, hd, hnonzero⟩ := hv
  have he := finite_recurrence_eq_scaled_response N μ v hrec d (by omega)
  exact hnonzero (by simpa [h0] using he)

/-- An endpoint zero is equivalent to a finite recurrence solution with
nonzero initial coefficient and zero endpoint. -/
theorem endpoint_zero_iff_finite_recurrence (N : ℕ) (μ : ℂ) :
    projectorResponse μ (N + 1) = 0 ↔
      ∃ v : ℕ → ℂ, v 0 ≠ 0 ∧ v (N + 1) = 0 ∧
        ∀ d ≤ N, coefficient v d = μ * v d := by
  constructor
  · intro hz
    refine ⟨projectorResponse μ, by simp, hz, ?_⟩
    intro d _
    exact projectorResponse_recurrence μ d
  · rintro ⟨v, h0, hend, hrec⟩
    have h := finite_recurrence_eq_scaled_response N μ v hrec (N + 1) (by omega)
    rw [hend] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h0

/-- Equivalent intrinsic formulation: nonvanishing may be witnessed anywhere
inside the finite carrier, rather than imposed at the initial coefficient. -/
theorem endpoint_zero_iff_nonzero_finite_recurrence (N : ℕ) (μ : ℂ) :
    projectorResponse μ (N + 1) = 0 ↔
      ∃ v : ℕ → ℂ, (∃ d ≤ N, v d ≠ 0) ∧ v (N + 1) = 0 ∧
        ∀ d ≤ N, coefficient v d = μ * v d := by
  constructor
  · intro hz
    refine ⟨projectorResponse μ, projectorResponse_nonzero_witness N μ, hz, ?_⟩
    intro d _
    exact projectorResponse_recurrence μ d
  · rintro ⟨v, hv, hend, hrec⟩
    exact (endpoint_zero_iff_finite_recurrence N μ).mpr
      ⟨v, initial_ne_zero_of_finite_recurrence N μ v hrec hv, hend, hrec⟩

/-- Away from the endpoint roots, the homogeneous finite Dirichlet problem
has only the zero solution on its full finite carrier. -/
theorem finite_zero_endpoint_solution_eq_zero (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (he : projectorResponse μ (N + 1) ≠ 0) (hend : v (N + 1) = 0)
    (hrec : ∀ d ≤ N, coefficient v d = μ * v d) :
    ∀ d ≤ N + 1, v d = 0 := by
  have h := finite_recurrence_eq_scaled_response N μ v hrec (N + 1) (by omega)
  rw [hend] at h
  have h0 : v 0 = 0 := (mul_eq_zero.mp h.symm).resolve_right he
  intro d hd
  simpa [h0] using finite_recurrence_eq_scaled_response N μ v hrec d hd

/-- A nonzero solution of the actual finite zero-endpoint recurrence supplies
the endpoint-zero condition and hence all existing critical-line conclusions. -/
theorem critical_line_of_finite_boundary_mode (compact : Bool) (N : ℕ)
    (s : ℂ) (v : ℕ → ℂ) (hv : ∃ d ≤ N, v d ≠ 0) (hend : v (N + 1) = 0)
    (hrec : ∀ d ≤ N, coefficient v d = casimir s * v d) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧
      AdmitsPositiveEnergy (casimir s) ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      parameterFrame (partnerParam s) = parameterFrame s ∧
      antipodalSwap * conjMatrix (parameterFrame s) =
        parameterFrame s * antipodalSwap := by
  apply critical_line_of_projectorResponse_zero compact N s
  exact (endpoint_zero_iff_nonzero_finite_recurrence N (casimir s)).mpr
    ⟨v, hv, hend, hrec⟩

end HilbertPolya.NoncompactEndpointCharacterization
