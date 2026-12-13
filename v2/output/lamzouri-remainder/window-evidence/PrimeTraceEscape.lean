import PrimeTraceOrder
import PrimeTraceLadder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Bounded seeds cannot guarantee the full split order

On the progression 1 modulo 4·(B+2)!, every offset x±2 of every seed
from 0 to B is a square. Each such seed lifts to a reciprocal pair of
squares in the prime field. Arbitrary compositions of trace harmonics
preserve this restriction, so the check at half of p−1 always fails
to separate the trace from 2.
-/

namespace CompactDualSpectrum

/-- When both offsets are squares, x is the pair sum of a square mode.
The two factors (u+v)/2 and (u−v)/2 are reciprocal. -/
theorem trace_square_lift {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x : K} (hp : IsSquare (x + 2)) (hm : IsSquare (x - 2)) :
    ∃ w : K, w ≠ 0 ∧ gaussianPair (w ^ 2) = x := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hm
  let w := (u + v) / 2
  have hi : w * ((u - v) / 2) = 1 := by
    unfold w
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination hv - hu
  have hw := left_ne_zero_of_mul_eq_one hi
  have hpair : gaussianPair w = u := by
    rw [gaussianPair, inv_eq_of_mul_eq_one_right hi]
    unfold w
    rw [← add_div, div_eq_iff h2]
    ring
  refine ⟨w, hw, ?_⟩
  rw [← secondTrace_pair hw, hpair, secondTrace, sq, ← hu, add_sub_cancel_right]

/-- Even a sequence of harmonics chosen one index at a time acts by a
single exponent on the lifted mode. The empty list leaves the seed intact. -/
theorem traceFast_foldl_pair {K : Type*} [Field K] {w : K} (hw : w ≠ 0) (ks : List ℕ) :
    ks.foldl traceFast (gaussianPair w) = gaussianPair (w ^ ks.prod) := by
  induction ks generalizing w with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, traceFast_pair hw, ih (pow_ne_zero k hw), ← pow_mul, List.prod_cons]

private theorem small_square {p B : ℕ} [Fact p.Prime]
    (hp : Odd p) (hr : p ≡ 1 [MOD 4 * (B + 2).factorial])
    (a : ℤ) (ha : a.natAbs ≤ B + 2) : IsSquare (a : ZMod p) := by
  by_cases h : a = 0
  · rw [h, Int.cast_zero]
    exact ⟨0, by simp⟩
  have hd : 4 * a.natAbs ∣ 4 * (B + 2).factorial :=
    Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (Int.natAbs_pos.mpr h) ha)
  apply ZMod.isSquare_of_jacobiSym_eq_one
  rw [jacobiSym.mod_right a hp]
  exact (congrArg (jacobiSym a) (hr.of_dvd hd)).trans
    ((jacobiSym.mod_right a (by decide : Odd 1)).symm.trans (jacobiSym.one_right a))

private theorem trace_half_blocks {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {a : ZMod p} (ha : traceFast a ((p - 1) / 2) = 2) :
    traceOrderCheck p a.val (p - 1) (p - 1).primeFactorsList = false := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hd : 2 ∣ p - 1 := by rw [Nat.odd_iff] at ho; omega
  have hm := (Nat.mem_primeFactorsList_iff_dvd (Nat.sub_pos_of_lt hp.one_lt).ne'
    Nat.prime_two).mpr hd
  apply Bool.eq_false_iff.mpr
  intro h
  have hu := ((traceOrderCheck_iff ..).mp h).2.2 2 hm
  rw [ZMod.natCast_zmod_val, ha, sub_self] at hu
  exact not_isUnit_zero hu

/-- Every fixed seed interval misses full order on arbitrarily large
primes, even after any finite sequence of trace harmonics. -/
theorem trace_escape_unbounded (B bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ p % 4 = 1 ∧
      ∀ x ≤ B, ∀ ks : List ℕ,
        let a := ks.foldl traceFast (x : ZMod p)
        traceFast a ((p - 1) / 2) = 2 ∧
          traceOrderCheck p a.val (p - 1) (p - 1).primeFactorsList = false := by
  let M := 4 * (B + 2).factorial
  have hM : M ≠ 0 := mul_ne_zero (by decide) (Nat.factorial_pos _).ne'
  obtain ⟨p, hb, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq bound hM (Nat.coprime_one_left M)
  haveI : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 = 1 := hr.of_dvd (dvd_mul_right 4 _)
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hp2 : ¬ p ∣ 2 := by
      have : p ≠ 2 := by omega
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr this
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hp2
  refine ⟨p, hb, hp, h4, ?_⟩
  intro x hx ks
  have hu : IsSquare ((x : ZMod p) + 2) := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
      small_square (B := B) ho hr ((x : ℤ) + 2) (by omega)
  have hv : IsSquare ((x : ZMod p) - 2) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using
      small_square (B := B) ho hr ((x : ℤ) - 2) (by omega)
  obtain ⟨w, hw, he⟩ := trace_square_lift h2 hu hv
  have hh : traceFast (ks.foldl traceFast (x : ZMod p)) ((p - 1) / 2) = 2 := by
    rw [← he, traceFast_foldl_pair (pow_ne_zero 2 hw),
      trace_pair_two_iff (pow_ne_zero _ (pow_ne_zero 2 hw)),
      pow_right_comm, ← pow_mul w 2 ((p - 1) / 2), show 2 * ((p - 1) / 2) = p - 1 by
        rw [Nat.odd_iff] at ho; omega, ZMod.pow_card_sub_one_eq_one hw, one_pow]
  exact ⟨hh, trace_half_blocks hp ho hh⟩

/-- In particular even an unrestricted choice of one harmonic index
cannot make the full order check succeed from these seeds. -/
theorem traceOrderCheck_misses_bounded_seeds (B bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧
      ∀ x ≤ B, ∀ k : ℕ, traceFast (traceFast (x : ZMod p) k) ((p - 1) / 2) = 2 ∧
        traceOrderCheck p (traceFast (x : ZMod p) k).val (p - 1)
          (p - 1).primeFactorsList = false := by
  obtain ⟨p, hb, hp, _, h⟩ := trace_escape_unbounded B bound
  exact ⟨p, hb, hp, fun x hx k ↦ h x hx [k]⟩

/-- Successful seeds still exist for these primes, and every one of
them lies above the prescribed cutoff. -/
theorem traceOrderCheck_first_seed_unbounded (B bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧
      (∃ x < p, traceOrderCheck p x (p - 1) (p - 1).primeFactorsList = true) ∧
      ∀ x : ℕ, traceOrderCheck p x (p - 1) (p - 1).primeFactorsList = true → B < x := by
  obtain ⟨p, hb, hp, _, h⟩ := trace_escape_unbounded B (max B bound)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, (le_max_right _ _).trans_lt hb, hp, traceOrderCheck_exists hp, ?_⟩
  intro x hx
  by_contra! hle
  have hxp : x < p := hle.trans_lt ((le_max_left _ _).trans_lt hb)
  have hf : traceOrderCheck p (x : ZMod p).val (p - 1) (p - 1).primeFactorsList = false :=
    (h x hle []).2
  rw [ZMod.val_natCast_of_lt hxp, hx] at hf
  contradiction

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_square_lift
#print axioms CompactDualSpectrum.traceFast_foldl_pair
#print axioms CompactDualSpectrum.trace_escape_unbounded
#print axioms CompactDualSpectrum.traceOrderCheck_misses_bounded_seeds
#print axioms CompactDualSpectrum.traceOrderCheck_first_seed_unbounded
