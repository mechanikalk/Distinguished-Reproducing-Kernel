import PrimeKummerDegree
import PrimePeriodBudget
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Two limitations of the Kummer shortcut

Arbitrarily large primes fail the degree divisibility condition. Separately,
we count bits visited by a specified implementation of the multi-shift
batch, in which every shift performs L complete passes through d words
of L bits each. This count imposes no lower bound on a different algorithm,
on a single-shift test, or on a run that exits early.
-/

namespace CompactDualSpectrum

private theorem three_mod_four_factor {n : ℕ} (h : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p a hp ih =>
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hp3, dvd_mul_right _ _⟩
    have ha : a % 4 = 3 := by
      rw [Nat.mul_mod] at h
      rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 by omega) with he | he | he <;>
        rw [he] at h <;> omega
    obtain ⟨q, hq, hq3, hqa⟩ := ih ha
    exact ⟨q, hq, hq3, dvd_mul_of_dvd_right hqa _⟩

/-- A prime divisor congruent to 3 modulo 4 of 4N! - 1 exceeds N.
For these primes the two-part of n - 1 is only 2. -/
theorem kummer_degree_misses_primes (bound : ℕ) :
    ∃ n : ℕ, bound ≤ n ∧ n.Prime ∧ 32 ≤ aksBits n ∧ ¬ kummerDegree n ∣ n - 1 := by
  let N := max bound (2 ^ 31)
  have hfact := Nat.factorial_pos N
  obtain ⟨n, hp, h3, hn⟩ := three_mod_four_factor
    (show (4 * N.factorial - 1) % 4 = 3 by omega)
  have hgt : N < n := by
    by_contra! hle
    have hmul : n ∣ 4 * N.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) _
    have hone := Nat.dvd_sub hmul hn
    rw [Nat.sub_sub_self (by omega)] at hone
    exact hp.not_dvd_one hone
  have h32 : 32 ≤ aksBits n := by
    have hlog : 31 ≤ n.log2 := (Nat.le_log2 hp.ne_zero).mpr ((le_max_right _ _).trans hgt.le)
    unfold aksBits
    omega
  refine ⟨n, (le_max_left _ _).trans hgt.le, hp, h32, ?_⟩
  have hdeg := (kummerDegree_bounds h32).2.1
  have hexp : 2 ≤ kummerExponent n := by
    by_contra! hsmall
    have hle : kummerDegree n ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right Nat.two_pos (show kummerExponent n ≤ 1 by omega)
    have hsq := Nat.pow_le_pow_left (show 31 ≤ aksBits n - 1 by omega) 2
    omega
  have h4 : 4 ∣ kummerDegree n := pow_dvd_pow 2 hexp
  intro hd
  have hzero := Nat.mod_eq_zero_of_dvd (h4.trans hd)
  omega

/-- Count every bit in each of L dense passes per shift. The lower
bound only applies to this specified batch footprint. -/
theorem period_dense_batch_footprint {L d : ℕ} (h32 : 32 ≤ L) (hd : (L - 1) ^ 2 < 3 * d) :
    L ^ 6 ≤ 256 * (periodChecks L d * L * d * L) := by
  have hdlo : L ^ 2 ≤ 16 * d := by
    have h := Nat.pow_le_pow_left (show L ≤ 2 * (L - 1) by omega) 2
    rw [mul_pow] at h
    omega
  have hs : L / 3 ≤ (2 * d).sqrt := by
    apply Nat.le_sqrt.mpr
    have h := Nat.pow_le_pow_left (show 3 * (L / 3) ≤ L by omega) 2
    rw [mul_pow, sq (L / 3)] at h
    omega
  have hc : L ^ 2 ≤ 16 * periodChecks L d := by
    have h := Nat.mul_le_mul_left L (show L ≤ 4 * (2 * d).sqrt by omega)
    rw [← sq, mul_left_comm L] at h
    unfold periodChecks
    omega
  calc
    L ^ 6 = L ^ 2 * L ^ 2 * L ^ 2 := by ring
    _ ≤ (16 * periodChecks L d) * (16 * d) * L ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hdlo)
    _ = 256 * (periodChecks L d * L * d * L) := by ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummer_degree_misses_primes
#print axioms CompactDualSpectrum.period_dense_batch_footprint
