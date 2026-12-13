import PrimeSeventyCode
import PrimeSeventyProbes
import PrimeSeventyProjection

/-!
# Complete projective curve, ball chart, and seventy Fourier coordinates

On the selected finite placement, both signs of the two-axis response
separate the points. The seventy-coordinate Fourier encoding realizes
negation as a permutation. Neither this encoding nor the chosen cubic
placement realizes doubling by a single projective matrix.
-/

namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem half_phase : ζ^35 = -1 := by
  have hs : (ζ^35)^2 = 1 := by rw [← pow_mul]; exact primitive.pow_eq_one
  exact (sq_eq_one_iff.mp hs).resolve_left
    (primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide))

/-- A shift by half the Fourier period implements negation. -/
theorem vector_neg (P : P256.E.Point) (k : Fin 70) :
    vector (-P) k = vector P (k + 35) := by
  rw [vector, vector, dft_apply, dft_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he : ζ^(k + 35).val = ζ^(k.val + 35) := by
    have hp := pow_mod_orderOf ζ (k.val + 35)
    rw [← primitive.eq_orderOf] at hp
    exact hp
  rw [raw_neg, Nat.mul_comm j.val k.val, pow_mul,
    Nat.mul_comm j.val (k+35).val, pow_mul, he, pow_add, half_phase, mul_pow]
  ring

/-- The fixed point gives a sharper test even using only the factor 71. -/
theorem period_seventy_one {d : ℕ} (v : P256.E.Point → Fin d → ℂ)
    (hv : ∀ P j, v P j ∈ extendedField) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2 : ℕ) • P)) :
    71 ≤ d := by
  have hm : 0 < 4 * (35 * (pR * nR)) := by decide +kernel
  have hc : Nat.Coprime (4 * (35 * (pR * nR))) 71 := by decide +kernel
  have hi : Irreducible (Polynomial.cyclotomic 71 ↥extendedField) :=
    Three.coprime_irreducible hm (by decide) hc (Complex.isPrimitiveRoot_exp _ hm.ne')
  exact fixed_period_bound (by decide) (by decide +kernel) hi v hv hn sep T step

/-- Applies independently of the formula used to compute the entries. -/
theorem no_seventy_scalars (v : P256.E.Point → Fin 70 → ℂ)
    (hv : ∀ P j, v P j ∈ extendedField) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) :
    ¬ Three.ProjectiveScalars v := by
  intro acts
  obtain ⟨T,h⟩ := acts 2 (by decide +kernel)
  exact (by decide : ¬ 71 ≤ (70 : ℕ)) (period_seventy_one v hv hn sep T h)

theorem no_fourier_scalars : ¬ Three.ProjectiveScalars vector :=
  no_seventy_scalars vector vector_mem vector_nonzero vector_separates

/-- Both coordinate signs are regular on the chosen finite image. -/
theorem regular_half (P : P256.E.Point) :
    ((probePair (1/2) P).1 ≠ 0 ∧ (probePair (1/2) P).2 ≠ 0) ∧
    ((probePair (-(1/2)) P).1 ≠ 0 ∧ (probePair (-(1/2)) P).2 ≠ 0) :=
  ⟨probe_regular _ (by norm_num) P, probe_regular _ (by norm_num) P⟩

/-- The two realizations agree as projective points, including infinity. -/
theorem placement_agrees (P : P256.E.Point) :
    middleChart (ballPoint P).val.1 (ballPoint P).val.2 = whole (lift P) :=
  (ball_eq_compact P).trans (compact_eq_whole P)

#print axioms half_phase
#print axioms vector_neg
#print axioms period_seventy_one
#print axioms no_seventy_scalars
#print axioms no_fourier_scalars
#print axioms regular_half
#print axioms placement_agrees

end CompactDualSpectrum.Seventy

