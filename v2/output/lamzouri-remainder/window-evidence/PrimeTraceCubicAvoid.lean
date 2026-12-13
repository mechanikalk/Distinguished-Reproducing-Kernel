import PrimeTraceEscape
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# A residue class avoiding both cubic derivative tests

For primes p congruent to 19 modulo 20 the trace 3 lifts to a mode
in the prime field, since its offsets 1 and 5 are squares. When p is
also 2 modulo 3, tripling preserves the order of that mode. Either
derivative hit would force its fourth power to be one, contradicting
the value of the fourth harmonic at the original seed.
-/

namespace CompactDualSpectrum

private theorem fourth_return {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    secondTrace (secondTrace (gaussianPair z)) = 2 ↔ z ^ 4 = 1 := by
  rw [secondTrace_pair hz, secondTrace_pair (pow_ne_zero 2 hz), ← pow_mul,
    show (2 : K) = gaussianPair 1 by rw [gaussianPair, inv_one, one_add_one_eq_two],
    gaussianPair_eq_iff (pow_ne_zero _ hz) one_ne_zero, mul_one, or_self]

private theorem cubic_hit_fourth_return {K : Type*} [Field K] {x : K}
    (h : x ^ 2 = 1 ∨ x ^ 2 = 3) :
    secondTrace (secondTrace (cubicTrace x)) = 2 := by
  rw [show cubicTrace x = x * (x ^ 2 - 3) by unfold cubicTrace; ring,
    secondTrace, secondTrace, mul_pow]
  rcases h with h | h <;> rw [h] <;> ring

/-- At this prime divisor of n, the orbit from 3 misses every zero of
the two tested polynomials x²−1 and x²−3. -/
theorem trace_cubic_avoid {n p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (h20 : p % 20 = 19) (h3 : p % 3 = 2) (hpn : p ∣ n) (k : ℕ) :
    (ZMod.castHom hpn (ZMod p) (cubicMode n 3 k)) ^ 2 ≠ 1 ∧
    (ZMod.castHom hpn (ZMod p) (cubicMode n 3 k)) ^ 2 ≠ 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnz (a : ℕ) (ha : 0 < a) (hlt : a < p) : (a : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hnz 2 (by decide) (by omega)
  have hu : IsSquare ((3 : ZMod p) + 2) := by
    have hj : jacobiSym 5 p = 1 := by
      rw [jacobiSym.mod_right 5 (Nat.odd_iff.mpr (by omega : p % 2 = 1)),
        show 4 * (5 : ℤ).natAbs = 20 by rfl, h20]
      norm_num
    rw [show (3 : ZMod p) + 2 = 5 by ring]
    simpa using ZMod.isSquare_of_jacobiSym_eq_one hj
  have hv : IsSquare ((3 : ZMod p) - 2) := ⟨1, by ring⟩
  obtain ⟨w, hw, hw3⟩ := trace_square_lift h2 hu hv
  let z := w ^ 2
  have hz : z ≠ 0 := pow_ne_zero 2 hw
  have hz3 : gaussianPair z = ((3 : ℕ) : ZMod p) := by simpa using hw3
  rw [cubicMode_pair hpn hz hz3, ← not_or]
  intro h
  have hf := cubic_hit_fourth_return h
  rw [cubicTrace_pair (pow_ne_zero _ hz), ← pow_mul, ← pow_succ,
    fourth_return (pow_ne_zero _ hz), ← pow_mul] at hf
  have hc : (orderOf z).Coprime (3 ^ (k + 1)) := by
    have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ p - 1)
    exact (hc3.symm.of_dvd_left (orderOf_dvd_of_pow_eq_one
      (ZMod.pow_card_sub_one_eq_one hz))).pow_right _
  have h4 : z ^ 4 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hf))
  have hbad := (fourth_return hz).mpr h4
  rw [hz3, Nat.cast_ofNat, secondTrace, secondTrace] at hbad
  have h45 : (3 : ZMod p) ^ 2 * 5 = 0 := by linear_combination hbad
  exact mul_ne_zero (pow_ne_zero 2 (by simpa using hnz 3 (by decide) (by omega)))
    (by simpa using hnz 5 (by decide) h5) h45

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_cubic_avoid
