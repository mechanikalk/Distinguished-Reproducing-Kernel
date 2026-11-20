import HilbertPolya.NativeCasimirQuadratic

/-!
Finite quadratic identities for the noncompact projector recurrence calculated
in `notes/native-radial-response-calculation.txt`. The recurrence is explicitly
defined here; `NoncompactRadialIdentification` proves its exact formal
differential/coherent-symbol intertwining. The geometric metric derivation is
recorded in that note. No self-adjoint operator domain or arithmetic-zero
admission is asserted.
-/

noncomputable section
namespace HilbertPolya.NoncompactProjectorQuadratic

open HilbertPolya.ResponseJet

/-- Rank-weight norm on the first `N+1` projector coefficients. -/
def rankNorm (N : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ d ∈ Finset.range (N+1), (d+1 : ℝ) * Complex.normSq (v d)

/-- Edge energy, including the edge to the endpoint `v (N+1)`. -/
def differenceEnergy (N : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ d ∈ Finset.range (N+1),
    (d+1 : ℝ)*(d+2)*(d+3)*Complex.normSq (v (d+1)-v d)

/-- Positive remainder after the discrete ground-state transformation. -/
def shiftedEnergy (N : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ d ∈ Finset.range (N+1), (d+3 : ℝ) *
    Complex.normSq (((d+2 : ℕ) : ℂ)*v (d+1)-((d+1 : ℕ) : ℂ)*v d)

/-- Coefficient action transposed from the noncompact projector images. -/
def coefficient (v : ℕ → ℂ) (d : ℕ) : ℂ :=
  (d : ℂ)*(d+2)*v (d-1) - (2*d+3)*(d+2)*v d +
    (d+2)*(d+3)*v (d+1)

def quadratic (N : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.range (N+1), star (v d)*(d+1)*coefficient v d

def weakResidual (N : ℕ) (μ : ℂ) (v : ℕ → ℂ) : ℂ :=
  quadratic N v - μ*(rankNorm N v : ℂ)

private theorem local_energy_identity (d : ℕ) (a b : ℂ) :
    (d+1 : ℝ)*(d+2)*(d+3)*Complex.normSq (b-a) =
      (d+1 : ℝ)*Complex.normSq a + (d+3 : ℝ)*
        Complex.normSq (((d+2 : ℕ) : ℂ)*b-((d+1 : ℕ) : ℂ)*a) +
      (d+1 : ℝ)*(d+2)*Complex.normSq a -
      (d+2 : ℝ)*(d+3)*Complex.normSq b := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Exact finite Hardy identity, retaining its endpoint term. -/
theorem hardy_identity (N : ℕ) (v : ℕ → ℂ) :
    differenceEnergy N v = rankNorm N v + 2*Complex.normSq (v 0) +
      shiftedEnergy N v - (N+2 : ℝ)*(N+3)*Complex.normSq (v (N+1)) := by
  induction N with
  | zero =>
      simpa [differenceEnergy, rankNorm, shiftedEnergy, add_comm, add_left_comm, add_assoc] using
        local_energy_identity 0 (v 0) (v 1)
  | succ N ih =>
      have he := local_energy_identity (N+1) (v (N+1)) (v (N+2))
      simp only [differenceEnergy, rankNorm, shiftedEnergy,
        Finset.sum_range_succ] at ih ⊢
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_assoc] at ih he ⊢
      linear_combination ih + he

theorem rankNorm_nonneg (N : ℕ) (v : ℕ → ℂ) : 0 ≤ rankNorm N v := by
  apply Finset.sum_nonneg
  intro d _
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem shiftedEnergy_nonneg (N : ℕ) (v : ℕ → ℂ) : 0 ≤ shiftedEnergy N v := by
  apply Finset.sum_nonneg
  intro d _
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem rankNorm_pos (N : ℕ) (v : ℕ → ℂ)
    (hv : ∃ d ≤ N, v d ≠ 0) : 0 < rankNorm N v := by
  obtain ⟨d, hd, hv⟩ := hv
  have hp : 0 < (d+1 : ℝ)*Complex.normSq (v d) := by
    apply mul_pos (by positivity)
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm
      (fun h => hv (Complex.normSq_eq_zero.mp h)))
  have hl : (d+1 : ℝ)*Complex.normSq (v d) ≤ rankNorm N v := by
    unfold rankNorm
    apply Finset.single_le_sum (f := fun i : ℕ => (i+1 : ℝ)*Complex.normSq (v i)) (a := d)
    · intro i _
      exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
    · exact Finset.mem_range.mpr (by omega)
  exact lt_of_lt_of_le hp hl

private theorem zero_of_shiftedEnergy_zero (N : ℕ) (v : ℕ → ℂ)
    (h0 : v 0 = 0) (he : shiftedEnergy N v = 0) :
    ∀ d ≤ N+1, v d = 0 := by
  intro d
  induction d with
  | zero => intro _; exact h0
  | succ d ih =>
      intro hd
      have hv := ih (by omega)
      have hl : (d+3 : ℝ)*
          Complex.normSq (((d+2 : ℕ) : ℂ)*v (d+1)-((d+1 : ℕ) : ℂ)*v d)
          ≤ shiftedEnergy N v := by
        unfold shiftedEnergy
        apply Finset.single_le_sum (f := fun i : ℕ => (i+3 : ℝ)*
          Complex.normSq (((i+2 : ℕ) : ℂ)*v (i+1)-((i+1 : ℕ) : ℂ)*v i)) (a := d)
        · intro i _
          exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
        · exact Finset.mem_range.mpr (by omega)
      rw [he] at hl
      have hz : Complex.normSq
          (((d+2 : ℕ) : ℂ)*v (d+1)-((d+1 : ℕ) : ℂ)*v d) = 0 := by
        have hn := Complex.normSq_nonneg
          (((d+2 : ℕ) : ℂ)*v (d+1)-((d+1 : ℕ) : ℂ)*v d)
        nlinarith
      have hh := Complex.normSq_eq_zero.mp hz
      rw [hv, mul_zero, sub_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (by omega : d+2 ≠ 0))

/-- Every nonzero finite vector with zero endpoint has energy strictly above
its rank norm. -/
theorem norm_lt_energy (N : ℕ) (v : ℕ → ℂ)
    (hb : v (N+1) = 0) (hv : ∃ d ≤ N, v d ≠ 0) :
    rankNorm N v < differenceEnergy N v := by
  have hi := hardy_identity N v
  rw [hb] at hi
  simp only [map_zero, mul_zero, sub_zero] at hi
  have hs := shiftedEnergy_nonneg N v
  have hn := Complex.normSq_nonneg (v 0)
  by_contra h
  have hh : differenceEnergy N v ≤ rankNorm N v := le_of_not_gt h
  have hz0 : Complex.normSq (v 0) = 0 := by linarith
  have hze : shiftedEnergy N v = 0 := by linarith
  obtain ⟨d, hd, hv⟩ := hv
  exact hv (zero_of_shiftedEnergy_zero N v
    (Complex.normSq_eq_zero.mp hz0) hze d (by omega))

/-- Discrete integration by parts, including the complex endpoint flux. -/
theorem quadratic_energy_boundary (N : ℕ) (v : ℕ → ℂ) :
    quadratic N v = -(differenceEnergy N v : ℂ) +
      (N+1 : ℂ)*(N+2)*(N+3)*star (v (N+1))*(v (N+1)-v N) := by
  induction N with
  | zero =>
      apply Complex.ext <;>
        simp [quadratic, differenceEnergy, coefficient, Complex.normSq_apply,
          Complex.mul_re, Complex.mul_im] <;> ring
  | succ N ih =>
      have hq : quadratic (N+1) v = quadratic N v +
          star (v (N+1))*(N+2)*coefficient v (N+1) := by
        simp only [quadratic, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        ring
      have he : differenceEnergy (N+1) v = differenceEnergy N v +
          (N+2 : ℝ)*(N+3)*(N+4)*Complex.normSq (v (N+2)-v (N+1)) := by
        simp only [differenceEnergy, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
          Nat.add_assoc]
        ring
      rw [hq, he, ih]
      apply Complex.ext <;>
        simp [coefficient, Complex.normSq_apply, Complex.mul_re,
          Complex.mul_im, Nat.cast_add, Nat.cast_one] <;> ring

theorem quadratic_eq_neg_energy (N : ℕ) (v : ℕ → ℂ)
    (hb : v (N+1) = 0) : quadratic N v = -(differenceEnergy N v : ℂ) := by
  rw [quadratic_energy_boundary, hb]
  simp

theorem weakResidual_parts (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (hb : v (N+1) = 0) :
    (weakResidual N μ v).im = -μ.im*rankNorm N v ∧
    (weakResidual N μ v).re = -differenceEnergy N v-μ.re*rankNorm N v := by
  rw [weakResidual, quadratic_eq_neg_energy N v hb]
  simp

/-- Matching this explicit finite recurrence forces the negative Casimir
region; the existence of a matching vector is an explicit premise. -/
theorem negative_region_of_weak_match (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (hb : v (N+1) = 0) (hv : ∃ d ≤ N, v d ≠ 0)
    (hm : weakResidual N μ v = 0) : μ.im = 0 ∧ μ.re < -1 := by
  have hp := rankNorm_pos N v hv
  have he := norm_lt_energy N v hb hv
  obtain ⟨hi, hr⟩ := weakResidual_parts N μ v hb
  rw [hm] at hi hr
  simp only [Complex.zero_im, Complex.zero_re] at hi hr
  constructor <;> nlinarith

theorem critical_line_of_weak_match (N : ℕ) (s : ℂ) (v : ℕ → ℂ)
    (hb : v (N+1) = 0) (hv : ∃ d ≤ N, v d ≠ 0)
    (hm : weakResidual N (casimir s) v = 0) : s.re = 1/2 ∧ s.im ≠ 0 := by
  obtain ⟨hi, hr⟩ := negative_region_of_weak_match N (casimir s) v hb hv hm
  norm_num [casimir, Complex.mul_im, Complex.mul_re] at hi hr
  have him : s.im ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg (2*s.re-1)]
  have hp : (2*s.re-1)*s.im = 0 := by nlinarith [hi]
  have hre := (mul_eq_zero.mp hp).resolve_right him
  exact ⟨by linarith, him⟩

end HilbertPolya.NoncompactProjectorQuadratic
