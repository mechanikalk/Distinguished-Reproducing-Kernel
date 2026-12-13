import PrimeCubicSeeds
import PrimeKummerDegree
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Primes missed by both the cubic and Kummer certificates

For primes congruent to 7 modulo 36, the predecessors lack a factor
of four, and neither adjacent integer contains a factor of nine.
Dirichlet's theorem gives arbitrarily large primes with both obstructions.
-/

namespace CompactDualSpectrum

private theorem cubicMode_mod_seed (n x k : ℕ) :
    cubicMode n (x % n) k = cubicMode n x k := by
  induction k with
  | zero => rw [cubicMode, cubicMode, ZMod.natCast_mod]
  | succ k ih => rw [cubicMode, cubicMode, ih]

/-- If neither adjacent integer is divisible by nine, no seed reaches
−1 after even one tripling, regardless of how many seeds are tried. -/
theorem cubicMode_ne_of_no_nine {n : ℕ} (hp : n.Prime) (h3 : n ≠ 3)
    (hm : ¬ 9 ∣ n - 1) (hp' : ¬ 9 ∣ n + 1) (x k : ℕ) (hk : 0 < k) :
    cubicMode n x k ≠ -1 := by
  intro hx
  have he : ∃ a : ℕ, a < n ∧ cubicMode n a k = -1 :=
    ⟨x % n, Nat.mod_lt _ hp.pos, (cubicMode_mod_seed n x k).trans hx⟩
  have h9 : 9 ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (show 2 ≤ k + 1 by omega)
  rcases (cubic_seed_iff hp h3).mp he with h | h
  · exact hm (h9.trans h)
  · exact hp' (h9.trans h)

/-- Even an unrestricted seed search for the cubic certificate together
with the Kummer degree test leaves arbitrarily large primes uncovered. -/
theorem cubic_kummer_misses_primes (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ n.Prime ∧ 32 ≤ aksBits n ∧ ¬ kummerDegree n ∣ n - 1 ∧
      ∀ x k : ℕ, n.sqrt + 1 < 3 ^ (k + 1) → cubicMode n x k ≠ -1 := by
  obtain ⟨n, hn, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq (max bound (2 ^ 31))
    (q := 36) (a := 7) (by decide) (by decide)
  change n % 36 = 7 at hr
  have hbig : 2 ^ 31 < n := (le_max_right _ _).trans_lt hn
  have hlog := (Nat.le_log2 hp.ne_zero).mpr hbig.le
  have h32 : 32 ≤ aksBits n := Nat.succ_le_succ hlog
  refine ⟨n, (le_max_left _ _).trans_lt hn, hp, h32, ?_, ?_⟩
  · have hsq := Nat.pow_le_pow_left (show 31 ≤ aksBits n - 1 by omega) 2
    have hexp : 2 ≤ kummerExponent n := by
      have hlo : 2 ^ 1 ≤ (aksBits n - 1) ^ 2 / 3 := by omega
      exact Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr hlo)
    have h4 : 4 ∣ kummerDegree n := pow_dvd_pow 2 hexp
    intro hd
    have h := h4.trans hd
    omega
  · intro x k hs
    have hsqrt : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    apply cubicMode_ne_of_no_nine hp (by omega) (by omega) (by omega)
    by_contra! hk
    rw [show k = 0 by omega] at hs
    omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.cubicMode_ne_of_no_nine
#print axioms CompactDualSpectrum.cubic_kummer_misses_primes
