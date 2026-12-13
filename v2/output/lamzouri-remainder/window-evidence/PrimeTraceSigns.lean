import PrimeCubicSeeds
import PrimeTraceLadder
import PrimeHarmonicP256
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Two negative quadratic characters for a reciprocal trace

A negative sign at each of x - 2 and x + 2 forces a nonsquare trace
parameter in the prime field. The signs of later modes depend only on
the parity of the index, except at the two endpoints.
-/

namespace CompactDualSpectrum

private theorem trace_square_transfer {K : Type*} [Field K] {z a t : K}
    (hz : z ≠ 0) (ht : a * z = t ^ 2) : IsSquare a ↔ IsSquare z ∨ a = 0 := by
  constructor
  · intro ha
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    left
    rw [← mul_div_cancel_left₀ z ha0, ht]
    exact (IsSquare.sq _).div ha
  · rintro (hs | rfl)
    · rw [← mul_div_cancel_right₀ a hz, ht]
      exact (IsSquare.sq _).div hs
    · exact IsSquare.zero

theorem gaussianPair_square_signs {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    (IsSquare (gaussianPair z - 2) ↔ IsSquare z ∨ gaussianPair z = 2) ∧
    (IsSquare (gaussianPair z + 2) ↔ IsSquare z ∨ gaussianPair z = -2) := by
  have hs : (gaussianPair z - 2) * z = (z - 1)^2 := by
    rw [gaussianPair, sub_mul, add_mul, inv_mul_cancel₀ hz]
    ring
  have ha : (gaussianPair z + 2) * z = (z + 1)^2 := by
    rw [gaussianPair, add_mul, add_mul, inv_mul_cancel₀ hz]
    ring
  rw [trace_square_transfer hz hs, trace_square_transfer hz ha, sub_eq_zero,
    ← eq_neg_iff_add_eq_zero]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem trace_nonsquare_euler {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : ¬ IsSquare a) : a ^ (p / 2) = -1 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  exact (ZMod.pow_div_two_eq_neg_one_or_one p ha0).resolve_left
    ((ZMod.euler_criterion p ha0).not.mp ha)

/-- The discriminant is a product of two nonsquares. Each lift of the
trace is itself a nonsquare. -/
theorem trace_negative_pair {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod p}
    (hm : ¬ IsSquare (x - 2)) (hp : ¬ IsSquare (x + 2)) :
    ∃ z : ZMod p, z ≠ 0 ∧ gaussianPair z = x ∧ ¬ IsSquare z := by
  have hprime : p.Prime := Fact.out
  haveI : NeZero (2 : ZMod p) := ⟨by
    simpa using (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).not.mpr hp2)⟩
  have hm0 : x - 2 ≠ 0 := fun h => hm (h.symm ▸ IsSquare.zero)
  have hp0 : x + 2 ≠ 0 := fun h => hp (h.symm ▸ IsSquare.zero)
  have hd : IsSquare (discrim 1 (-x) 1) := by
    rw [show discrim 1 (-x) 1 = (x - 2) * (x + 2) by unfold discrim; ring,
      ZMod.euler_criterion p (mul_ne_zero hm0 hp0), mul_pow,
      trace_nonsquare_euler hm, trace_nonsquare_euler hp, neg_mul_neg, one_mul]
  obtain ⟨z, he⟩ := exists_quadratic_eq_zero one_ne_zero hd
  have hz : z ≠ 0 := by rintro rfl; simp at he
  have hx : gaussianPair z = x := by
    apply mul_right_cancel₀ hz
    rw [gaussianPair, add_mul, inv_mul_cancel₀ hz]
    linear_combination he
  refine ⟨z, hz, hx, fun h => hm ?_⟩
  rw [← hx]
  exact (gaussianPair_square_signs hz).1.mpr (Or.inl h)

/-- The half-index trace at a prime with two negative signs is −2. -/
theorem trace_negative_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod p}
    (hm : ¬ IsSquare (x - 2)) (hp : ¬ IsSquare (x + 2)) :
    traceFast x ((p - 1) / 2) = -2 := by
  obtain ⟨z, hz, rfl, hs⟩ := trace_negative_pair hp2 hm hp
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  rw [traceFast_pair hz, show (p - 1) / 2 = p / 2 by omega, trace_nonsquare_euler hs,
    gaussianPair]
  norm_num

/-- Even indices give two squares. At odd indices the only square
offsets are the ones equal to zero, at the endpoints. -/
theorem trace_negative_signs {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod p}
    (hm : ¬ IsSquare (x - 2)) (hp : ¬ IsSquare (x + 2)) (k : ℕ) :
    (IsSquare (traceFast x k - 2) ↔ Even k ∨ traceFast x k = 2) ∧
    (IsSquare (traceFast x k + 2) ↔ Even k ∨ traceFast x k = -2) := by
  obtain ⟨z, hz, rfl, hs⟩ := trace_negative_pair hp2 hm hp
  haveI : Fact (2 < p) := ⟨lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm⟩
  have he : IsSquare (z ^ k) ↔ Even k := by
    rw [ZMod.euler_criterion p (pow_ne_zero k hz), ← pow_mul, Nat.mul_comm k, pow_mul,
      trace_nonsquare_euler hs, neg_one_pow_eq_one_iff_even (CharP.neg_one_ne_one _ p)]
  rw [traceFast_pair hz, ← he]
  exact gaussianPair_square_signs (pow_ne_zero _ hz)

/-- A mode can serve recursively as another seed with two negative signs
exactly at odd indices that avoid both endpoints. -/
theorem trace_negative_mode_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod p}
    (hm : ¬ IsSquare (x - 2)) (hp : ¬ IsSquare (x + 2)) (k : ℕ) :
    (¬ IsSquare (traceFast x k - 2) ∧ ¬ IsSquare (traceFast x k + 2)) ↔
      Odd k ∧ traceFast x k ≠ 2 ∧ traceFast x k ≠ -2 := by
  obtain ⟨hl, hr⟩ := trace_negative_signs hp2 hm hp k
  rw [hl, hr, ← Nat.not_even_iff_odd]
  tauto

/-- At an odd index the positive endpoint is impossible. -/
theorem trace_negative_odd_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod p}
    (hm : ¬ IsSquare (x - 2)) (hp : ¬ IsSquare (x + 2)) {k : ℕ} (hk : Odd k) :
    traceFast x k ≠ 2 := by
  intro he
  have hs : IsSquare (traceFast x k + 2) := ⟨2, by rw [he]; ring⟩
  have hn := ((trace_negative_signs hp2 hm hp k).2.mp hs).resolve_left
    (Nat.not_even_iff_odd.mpr hk)
  rw [he] at hn
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).not.mpr hp2)
  apply mul_ne_zero h2 h2
  linear_combination hn

/-- When p is 1 modulo 4, odd modes preserve both negative signs
without a separate check at either endpoint. -/
theorem trace_negative_odd_mod_four {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) {x : ZMod p}
    (hm : ¬ IsSquare (x - 2)) (hp : ¬ IsSquare (x + 2)) {k : ℕ} (hk : Odd k) :
    ¬ IsSquare (traceFast x k - 2) ∧ ¬ IsSquare (traceFast x k + 2) := by
  have hp2 : p ≠ 2 := by omega
  have he := trace_negative_odd_ne_two hp2 hm hp hk
  refine (trace_negative_mode_iff hp2 hm hp k).mpr ⟨hk, he, ?_⟩
  intro hn
  have hs : IsSquare (traceFast x k - 2) := by
    rw [hn, show (-2 : ZMod p) - 2 = -1 * (2 : ZMod p)^2 by ring]
    exact (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)).mul (IsSquare.sq _)
  exact he (((trace_negative_signs hp2 hm hp k).1.mp hs).resolve_left
    (Nat.not_even_iff_odd.mpr hk))

namespace GridComparison

/-- Specialization to the two P-256 seeds, conditional on primality of the
supplied modulus. The Jacobi character evaluations are unconditional. -/
theorem p256_trace_negative_halves [Fact pR.Prime] :
    traceFast (xR : ZMod pR) ((pR - 1) / 2) = -2 ∧
    traceFast (bR : ZMod pR) ((pR - 1) / 2) = -2 := by
  have hp2 : pR ≠ 2 := by decide +kernel
  obtain ⟨hm, hp⟩ := p256_generator_symbols
  obtain ⟨hm', hp'⟩ := p256_critical_symbols
  constructor
  · apply trace_negative_half hp2
    · simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using
        ZMod.nonsquare_of_jacobiSym_eq_neg_one hm
    · simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
        ZMod.nonsquare_of_jacobiSym_eq_neg_one hp
  · apply trace_negative_half hp2
    · simpa only [Int.cast_sub, Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hm'
    · simpa only [Int.cast_add, Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hp'

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
/-- Direct evaluation of the binary trace ladder for these two inputs.
This arithmetic check is independent of a primality proof for the modulus. -/
theorem p256_trace_negative_halves_checked :
    traceFast (xR : ZMod pR) ((pR - 1) / 2) = -2 ∧
    traceFast (bR : ZMod pR) ((pR - 1) / 2) = -2 := by
  constructor <;> decide +kernel

end GridComparison
end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianPair_square_signs
#print axioms CompactDualSpectrum.trace_negative_pair
#print axioms CompactDualSpectrum.trace_negative_half
#print axioms CompactDualSpectrum.trace_negative_signs
#print axioms CompactDualSpectrum.trace_negative_mode_iff
#print axioms CompactDualSpectrum.trace_negative_odd_ne_two
#print axioms CompactDualSpectrum.trace_negative_odd_mod_four
#print axioms CompactDualSpectrum.GridComparison.p256_trace_negative_halves
#print axioms CompactDualSpectrum.GridComparison.p256_trace_negative_halves_checked
