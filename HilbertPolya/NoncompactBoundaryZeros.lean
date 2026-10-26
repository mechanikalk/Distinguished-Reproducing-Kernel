import HilbertPolya.NoncompactProjectorQuadratic
import HilbertPolya.CasimirFrameBalance
import HilbertPolya.CriticalLineEnergyNecessity

/-!
The normalized formal solution of the noncompact projector recurrence and the
unconditional critical-line location of all its finite boundary zeros.

In `CasimirBoundaryResidual`, truncating the compact radial recurrence at degree
`N` produced boundary polynomials with roots `μ = k(k+2) ≥ 0`, which never lie
on the critical line `Re s = 1/2`.

In `NoncompactProjectorQuadratic`, the noncompact projector recurrence
`coefficient v d = d(d+2) v(d-1) - (2d+3)(d+2) v d + (d+2)(d+3) v(d+1)`
satisfies the discrete Hardy inequality `rankNorm N v < differenceEnergy N v`
whenever `v (N+1) = 0` and `v` is nonzero on `0..N`.

This module constructs the canonical normalized solution `projectorResponse μ : ℕ → ℂ`
(`v 0 = 1`) of `coefficient v d = μ * v d` for every `μ : ℂ` and proves:
1. `projectorResponse μ` satisfies `coefficient (projectorResponse μ) d = μ * projectorResponse μ d`
   for all `d : ℕ`, so `weakResidual N μ (projectorResponse μ) = 0` holds
   identically for every `N : ℕ` and `μ : ℂ`.
2. Because `projectorResponse μ 0 = 1 ≠ 0`, the nonvanishing premise
   `∃ d ≤ N, projectorResponse μ d ≠ 0` holds unconditionally for every `N` and `μ`.
3. Consequently, for EVERY `N : ℕ` and `s : ℂ`, any root of the boundary condition
   `projectorResponse (casimir s) (N + 1) = 0`
   satisfies `s.re = 1 / 2 ∧ s.im ≠ 0`, `AdmitsPositiveEnergy (casimir s)`,
   and native four-marker Gram channel balance. This does not identify these
   finite endpoint polynomials with an arithmetic readout. Vanishing flux alone
   is weaker than a zero endpoint, as the constant solution at `μ = 0` shows.
4. Summing `(d + 1) * coefficient v d` yields the exact linear telescoping identity
   `∑_{d=0}^N (d + 1) * coefficient v d = (N + 1)(N + 2)(N + 3) * (v (N + 1) - v N)`.
-/

noncomputable section
namespace HilbertPolya.NoncompactBoundaryZeros

open Finset Matrix
open HilbertPolya.ResponseJet
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer

/-- Two-step state `(v d, v (d + 1))` for the second-order noncompact projector
recurrence `coefficient v d = μ * v d`. -/
def projectorStep (μ : ℂ) (d : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2,
    (((2 * (d : ℂ) + 5) * ((d : ℂ) + 3) + μ) * p.2 -
      ((d : ℂ) + 1) * ((d : ℂ) + 3) * p.1) /
      (((d : ℂ) + 3) * ((d : ℂ) + 4)))

/-- The auxiliary pair sequence `(v d, v (d + 1))` starting from
`v 0 = 1` and `v 1 = (6 + μ) / 6`. -/
def projectorPair (μ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, (6 + μ) / 6)
  | d + 1 => projectorStep μ d (projectorPair μ d)

/-- The canonical normalized solution `v_d(μ)` of the noncompact projector
recurrence `coefficient v d = μ * v d` with `v_0(μ) = 1`. -/
def projectorResponse (μ : ℂ) (d : ℕ) : ℂ :=
  (projectorPair μ d).1

theorem projectorPair_snd (μ : ℂ) (d : ℕ) :
    (projectorPair μ d).2 = projectorResponse μ (d + 1) := rfl

@[simp] theorem projectorResponse_zero (μ : ℂ) :
    projectorResponse μ 0 = 1 := rfl

theorem projectorResponse_one (μ : ℂ) :
    projectorResponse μ 1 = (6 + μ) / 6 := rfl

private theorem denom_succ_ne_zero (d : ℕ) :
    ((d : ℂ) + 3) * ((d : ℂ) + 4) ≠ 0 := by
  have h3 : (d : ℂ) + 3 ≠ 0 := by exact_mod_cast (show d + 3 ≠ 0 by omega)
  have h4 : (d : ℂ) + 4 ≠ 0 := by exact_mod_cast (show d + 4 ≠ 0 by omega)
  exact mul_ne_zero h3 h4

theorem projectorResponse_succ_succ (μ : ℂ) (d : ℕ) :
    projectorResponse μ (d + 2) =
      (((2 * (d : ℂ) + 5) * ((d : ℂ) + 3) + μ) * projectorResponse μ (d + 1) -
        ((d : ℂ) + 1) * ((d : ℂ) + 3) * projectorResponse μ d) /
        (((d : ℂ) + 3) * ((d : ℂ) + 4)) := by
  change (projectorStep μ d (projectorPair μ d)).2 = _
  simp [projectorStep, projectorPair_snd, projectorResponse]

theorem projectorResponse_two (μ : ℂ) :
    projectorResponse μ 2 = (μ ^ 2 + 21 * μ + 72) / 72 := by
  rw [projectorResponse_succ_succ μ 0, projectorResponse_zero, projectorResponse_one]
  norm_num
  ring

/-- `projectorResponse μ` solves the exact recurrence
`coefficient (projectorResponse μ) d = μ * projectorResponse μ d` for all `d : ℕ`. -/
theorem projectorResponse_recurrence (μ : ℂ) (d : ℕ) :
    coefficient (projectorResponse μ) d = μ * projectorResponse μ d := by
  cases d with
  | zero =>
    unfold coefficient
    rw [projectorResponse_zero, projectorResponse_one]
    norm_num
    ring
  | succ d =>
    unfold coefficient
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hrec := projectorResponse_succ_succ μ d
    have hmul := mul_div_cancel₀
      (((2 * (d : ℂ) + 5) * ((d : ℂ) + 3) + μ) * projectorResponse μ (d + 1) -
        ((d : ℂ) + 1) * ((d : ℂ) + 3) * projectorResponse μ d)
      (denom_succ_ne_zero d)
    rw [← hrec] at hmul
    linear_combination hmul

/-- Because `projectorResponse μ` solves the recurrence at every degree `d`,
its weak residual `weakResidual N μ (projectorResponse μ)` vanishes identically
for every truncation degree `N` and every complex parameter `μ`. -/
theorem projectorResponse_weakResidual_zero (N : ℕ) (μ : ℂ) :
    weakResidual N μ (projectorResponse μ) = 0 := by
  unfold weakResidual quadratic rankNorm
  push_cast
  rw [mul_sum]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro d _
  rw [projectorResponse_recurrence, Complex.normSq_eq_conj_mul_self,
    Complex.star_def]
  ring

/-- Normalization at `d = 0` supplies the nonvanishing witness for every `N` and `μ`. -/
theorem projectorResponse_nonzero_witness (N : ℕ) (μ : ℂ) :
    ∃ d ≤ N, projectorResponse μ d ≠ 0 :=
  ⟨0, Nat.zero_le N, by simp [projectorResponse_zero]⟩

/-- Any root `μ` of the finite boundary condition `projectorResponse μ (N + 1) = 0`
lies strictly in the real negative hyperbolic region `μ.im = 0 ∧ μ.re < -1`. -/
theorem negative_region_of_projectorResponse_zero (N : ℕ) (μ : ℂ)
    (hzero : projectorResponse μ (N + 1) = 0) :
    μ.im = 0 ∧ μ.re < -1 :=
  negative_region_of_weak_match N μ (projectorResponse μ) hzero
    (projectorResponse_nonzero_witness N μ)
    (projectorResponse_weakResidual_zero N μ)

/-- Critical-line location of the explicitly constructed finite boundary zeros:
For EVERY `N : ℕ` and EVERY `s : ℂ`, if `projectorResponse (casimir s) (N + 1) = 0`,
then without any external positivity or eigenvector assumptions:
1. `s.re = 1 / 2` and `s.im ≠ 0`.
2. `AdmitsPositiveEnergy (casimir s)`.
3. The native four-marker Gram pullback is channel-balanced (`K(s) 2 2 = K(s) 0 0`).
4. `parameterFrame s` satisfies same-parameter conjugate-antipodal symmetry. -/
theorem critical_line_of_projectorResponse_zero (compact : Bool) (N : ℕ) (s : ℂ)
    (hzero : projectorResponse (casimir s) (N + 1) = 0) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧
      AdmitsPositiveEnergy (casimir s) ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      parameterFrame (partnerParam s) = parameterFrame s ∧
      antipodalSwap * conjMatrix (parameterFrame s) =
        parameterFrame s * antipodalSwap := by
  have hreg := negative_region_of_projectorResponse_zero N (casimir s) hzero
  have hpos : AdmitsPositiveEnergy (casimir s) :=
    (positive_energy_iff_casimir_region (casimir s)).mpr hreg
  obtain ⟨hsre, hsim⟩ := (positive_energy_iff_critical_line s).mp hpos
  exact ⟨hsre, hsim, hpos,
    (nativePullbackGram_balanced_iff_critical_line compact s).mpr hsre,
    (partnerFrame_eq_self_iff s).mpr hsre,
    (parameterFrame_conjugate_iff s).mpr hsre⟩

/-- Exact telescoping identity for the rank-weighted linear sum of the
noncompact projector recurrence `coefficient v d` for an arbitrary sequence `v`. -/
theorem weighted_coefficient_telescopes (N : ℕ) (v : ℕ → ℂ) :
    (∑ d ∈ range (N + 1), ((d : ℂ) + 1) * coefficient v d) =
      ((N : ℂ) + 1) * ((N : ℂ) + 2) * ((N : ℂ) + 3) * (v (N + 1) - v N) := by
  induction N with
  | zero =>
    simp [coefficient]
    ring
  | succ N ih =>
    rw [sum_range_succ, ih]
    unfold coefficient
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- Rank-weighted linear moment sum `∑_{d=0}^N (d + 1) * v_d`. -/
def projectorMomentSum (N : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∑ d ∈ range (N + 1), ((d : ℂ) + 1) * v d

/-- For `projectorResponse μ`, the rank-weighted moment sum multiplied by `μ`
equals the exact boundary difference flux at `N + 1`. -/
theorem mu_mul_projectorMomentSum (N : ℕ) (μ : ℂ) :
    μ * projectorMomentSum N (projectorResponse μ) =
      ((N : ℂ) + 1) * ((N : ℂ) + 2) * ((N : ℂ) + 3) *
        (projectorResponse μ (N + 1) - projectorResponse μ N) := by
  unfold projectorMomentSum
  rw [mul_sum]
  have htel := weighted_coefficient_telescopes N (projectorResponse μ)
  rw [← htel]
  apply sum_congr rfl
  intro d _
  rw [projectorResponse_recurrence]
  ring

/-- Explicit degree-1 boundary zero: `projectorResponse μ 1 = 0 ↔ μ = -6`. -/
theorem projectorResponse_one_zero_iff (μ : ℂ) :
    projectorResponse μ 1 = 0 ↔ μ = -6 := by
  rw [projectorResponse_one, div_eq_zero_iff]
  norm_num
  constructor <;> intro h <;> linear_combination h

/-- Normalization at zero and the full recurrence determine the sequence. -/
theorem projectorResponse_unique (μ : ℂ) (v : ℕ → ℂ)
    (h0 : v 0 = 1) (hrec : ∀ d, coefficient v d = μ * v d) :
    v = projectorResponse μ := by
  funext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa using h0
    | succ d =>
      have hd := ih d (by omega)
      have hp := ih (d-1) (by omega)
      have hv := hrec d
      have hr := projectorResponse_recurrence μ d
      unfold coefficient at hv hr
      rw [hd, hp] at hv
      have hh : ((d : ℂ)+2)*((d : ℂ)+3) *
          (v (d+1)-projectorResponse μ (d+1)) = 0 := by
        linear_combination hv - hr
      have hn : ((d : ℂ)+2)*((d : ℂ)+3) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (by omega : d+2 ≠ 0)
        · exact_mod_cast (by omega : d+3 ≠ 0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

/-- At zero Casimir the normalized sequence is constant. Its flux vanishes,
while its endpoint does not. Thus zero flux alone cannot give the strict bound. -/
@[simp] theorem projectorResponse_zero_parameter (d : ℕ) :
    projectorResponse 0 d = 1 := by
  have h := projectorResponse_unique 0 (fun _ => 1) rfl (by
    intro k
    simp only [coefficient]
    ring)
  exact (congrFun h d).symm

theorem zero_parameter_flux (N : ℕ) :
    star (projectorResponse 0 (N+1)) *
      (projectorResponse 0 (N+1) - projectorResponse 0 N) = 0 ∧
    projectorResponse 0 (N+1) ≠ 0 := by
  simp

/-- The linear residual identity keeps the boundary difference and the moment
separate; neither term is discarded by taking a scalar sum. -/
theorem weighted_residual_telescopes (N : ℕ) (μ : ℂ) (v : ℕ → ℂ) :
    (∑ d ∈ range (N+1), ((d : ℂ)+1)*(coefficient v d-μ*v d)) =
      ((N : ℂ)+1)*((N : ℂ)+2)*((N : ℂ)+3)*(v (N+1)-v N) -
        μ * projectorMomentSum N v := by
  calc
    _ = (∑ d ∈ range (N+1), ((d : ℂ)+1)*coefficient v d) -
        ∑ d ∈ range (N+1), ((d : ℂ)+1)*(μ*v d) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = _ := ?_
  rw [weighted_coefficient_telescopes]
  congr 1
  unfold projectorMomentSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- At a zero endpoint, the remaining moment satisfies the exact boundary law. -/
theorem boundary_zero_moment (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N+1) = 0) :
    ((N : ℂ)+1)*((N : ℂ)+2)*((N : ℂ)+3)*projectorResponse μ N +
      μ * projectorMomentSum N (projectorResponse μ) = 0 := by
  rw [mu_mul_projectorMomentSum, hz]
  ring

/-- Explicit quadratic endpoint equation, with the normalization retained. -/
theorem projectorResponse_two_zero_iff (μ : ℂ) :
    projectorResponse μ 2 = 0 ↔ μ^2 + 21*μ + 72 = 0 := by
  rw [projectorResponse_two, div_eq_zero_iff]
  norm_num

/-- The quadratic endpoint roots satisfy the same strict region as every stage. -/
theorem quadratic_roots_negative_region (μ : ℂ)
    (hz : μ^2 + 21*μ + 72 = 0) : μ.im = 0 ∧ μ.re < -1 := by
  exact negative_region_of_projectorResponse_zero 1 μ
    ((projectorResponse_two_zero_iff μ).mpr hz)

/-- Consecutive coefficients of the normalized response never both vanish. -/
theorem projectorResponse_not_adjacent_zero (μ : ℂ) (N : ℕ) :
    ¬ (projectorResponse μ N = 0 ∧ projectorResponse μ (N+1) = 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rintro ⟨h1, h2⟩
    have hr := projectorResponse_recurrence μ (N+1)
    unfold coefficient at hr
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hr
    rw [h1, h2] at hr
    have hp : ((N : ℂ)+1)*((N : ℂ)+3)*projectorResponse μ N = 0 := by
      linear_combination hr
    have hn : ((N : ℂ)+1)*((N : ℂ)+3) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (by omega : N+1 ≠ 0)
      · exact_mod_cast (by omega : N+3 ≠ 0)
    exact ih ⟨(mul_eq_zero.mp hp).resolve_left hn, h1⟩

theorem preceding_value_ne_zero (μ : ℂ) (N : ℕ)
    (hz : projectorResponse μ (N+1) = 0) : projectorResponse μ N ≠ 0 := by
  intro hp
  exact projectorResponse_not_adjacent_zero μ N ⟨hp, hz⟩

/-- Endpoint matching is not vanishing of the rank-weighted linear moment:
at every finite matched root the latter is nonzero. -/
theorem moment_ne_zero_of_boundary_zero (μ : ℂ) (N : ℕ)
    (hz : projectorResponse μ (N+1) = 0) :
    projectorMomentSum N (projectorResponse μ) ≠ 0 := by
  intro hm
  have he := boundary_zero_moment N μ hz
  rw [hm, mul_zero, add_zero] at he
  have hn : ((N : ℂ)+1)*((N : ℂ)+2)*((N : ℂ)+3) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact_mod_cast (by omega : N+1 ≠ 0)
      · exact_mod_cast (by omega : N+2 ≠ 0)
    · exact_mod_cast (by omega : N+3 ≠ 0)
  exact preceding_value_ne_zero μ N hz ((mul_eq_zero.mp he).resolve_left hn)

end HilbertPolya.NoncompactBoundaryZeros

