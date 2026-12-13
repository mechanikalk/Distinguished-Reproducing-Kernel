import PrimeTraceP256
import PrimeTraceSigns
import PrimeTraceEscape

/-!
# Exact P-256 periods and the direction of harmonic reachability

Let D_k be the k-th reciprocal trace. Here a "return" means D_k = 2.
The return sets are found by a certified factorization and exact order
checks, independently of the elliptic point order.
-/

namespace CompactDualSpectrum

/-- Every harmonic of a reciprocal mode has order dividing the original
order. This includes adaptive choices, once the list of indices is given. -/
theorem trace_chain_period {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    (ks : List ℕ) (k : ℕ) :
    traceFast (ks.foldl traceFast (gaussianPair z)) k = 2 ↔ orderOf z ∣ ks.prod * k := by
  rw [traceFast_foldl_pair hz, trace_pair_two_iff (pow_ne_zero _ hz), ← pow_mul,
    orderOf_dvd_iff_pow_eq_one]

namespace GridComparison

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem p256_b_lift :
    ∃ z : ZMod pR, z ≠ 0 ∧ gaussianPair z = (bR : ZMod pR) ∧ orderOf z = pR-1 := by
  obtain ⟨hm, hp⟩ := p256_critical_symbols
  have hn : ¬ IsSquare ((bR : ZMod pR) - 2) := by
    simpa only [Int.cast_sub, Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hm
  have ha : ¬ IsSquare ((bR : ZMod pR) + 2) := by
    simpa only [Int.cast_add, Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hp
  obtain ⟨z, hz, hx, _⟩ := trace_negative_pair (by decide +kernel) hn ha
  exact ⟨z, hz, hx, traceOrderCheck_exact (by decide +kernel) traceFactorsB_prime
    p256_orderCheck_B (dvd_refl pR) hz
    (hx.trans (by decide +kernel : (bR : ZMod pR) = bR.toNat))⟩

theorem p256_x_lift :
    ∃ z : ZMod pR, z ≠ 0 ∧ gaussianPair z = xR ∧ orderOf z = (pR-1)/3 := by
  obtain ⟨hm, hp⟩ := p256_generator_symbols
  have hn : ¬ IsSquare ((xR : ZMod pR) - 2) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using
      ZMod.nonsquare_of_jacobiSym_eq_neg_one hm
  have ha : ¬ IsSquare ((xR : ZMod pR) + 2) := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
      ZMod.nonsquare_of_jacobiSym_eq_neg_one hp
  obtain ⟨z, hz, hx, _⟩ := trace_negative_pair (by decide +kernel) hn ha
  exact ⟨z, hz, hx, traceOrderCheck_exact (by decide +kernel) traceFactorsX_prime
    p256_orderCheck_X (dvd_refl pR) hz hx⟩

/-- Exact return frequencies after every finite sequence of harmonics. -/
theorem p256_chain_returns (ks : List ℕ) (k : ℕ) :
    (traceFast (ks.foldl traceFast (bR : ZMod pR)) k = 2 ↔ pR-1 ∣ ks.prod * k) ∧
    (traceFast (ks.foldl traceFast (xR : ZMod pR)) k = 2 ↔ (pR-1)/3 ∣ ks.prod * k) := by
  obtain ⟨u, hu, heu, ho⟩ := p256_b_lift
  obtain ⟨v, hv, hev, hv'⟩ := p256_x_lift
  rw [← heu, ← hev, trace_chain_period hu, trace_chain_period hv, ho, hv']
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- There is an index taking b to the generator abscissa, with precisely
the loss of a factor of three. No discrete logarithm is computed. -/
theorem p256_b_reaches_x :
    ∃ j : ℕ, 0 < j ∧ j < pR-1 ∧ (pR-1).gcd j = 3 ∧
      traceFast (bR : ZMod pR) j = xR := by
  obtain ⟨u, hu, heu, ho⟩ := p256_b_lift
  obtain ⟨v, _, hev, hv'⟩ := p256_x_lift
  haveI : NeZero (pR-1) := ⟨by decide +kernel⟩
  have hvr : v ^ (pR-1) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hv']
    decide +kernel
  obtain ⟨j, hj, he⟩ := (IsPrimitiveRoot.iff_orderOf.mpr ho).eq_pow_of_pow_eq_one hvr
  have hj0 : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero] at he
    rw [← he, orderOf_one] at hv'
    exact (by decide +kernel : 1 ≠ (pR-1)/3) hv'
  refine ⟨j, hj0, hj, ?_, by rw [← heu, traceFast_pair hu, he, hev]⟩
  rw [← he, orderOf_pow' u hj0.ne', ho] at hv'
  have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left (pR-1) j)
  rw [hv'] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide +kernel : 0 < (pR-1)/3)
  rw [h]
  decide +kernel

theorem p256_x_never_reaches_b (ks : List ℕ) :
    ks.foldl traceFast (xR : ZMod pR) ≠ (bR : ZMod pR) := by
  intro he
  have h := (p256_chain_returns ks ((pR-1)/3)).2.mpr (dvd_mul_left _ _)
  rw [he, p256_third_contrast.2] at h
  exact (by decide +kernel : (-1 : ZMod pR) ≠ 2) h

end GridComparison
end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_chain_period
#print axioms CompactDualSpectrum.GridComparison.p256_b_lift
#print axioms CompactDualSpectrum.GridComparison.p256_x_lift
#print axioms CompactDualSpectrum.GridComparison.p256_chain_returns
#print axioms CompactDualSpectrum.GridComparison.p256_b_reaches_x
#print axioms CompactDualSpectrum.GridComparison.p256_x_never_reaches_b
