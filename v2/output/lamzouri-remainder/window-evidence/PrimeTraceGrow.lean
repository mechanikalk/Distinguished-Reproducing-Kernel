import PrimeTraceStrip

/-!
# Certifying an additional divisor of each residue group order

Check a candidate s against the factor list for n − 1. Only primes
dividing s require a trace test. For every prime divisor p of n the
split lift lies in the prime field, so each certified part divides p − 1.
The completeness argument uses the order found by stripping the factors
only when n is prime.
-/

namespace CompactDualSpectrum

def traceGrowOK (n a s : ℕ) (qs : List ℕ) : Bool :=
  decide (a.Coprime n) && decide (0 < s ∧ s ∣ n - 1) &&
    qs.all fun q => if q ∣ s then traceRadixCheck n (traceSplitSeed n a) s q else true

theorem traceGrowOK_iff (n a s : ℕ) (qs : List ℕ) :
    traceGrowOK n a s qs = true ↔ a.Coprime n ∧ 0 < s ∧ s ∣ n - 1 ∧
      ∀ q ∈ qs, q ∣ s → traceRadixCheck n (traceSplitSeed n a) s q = true := by
  simp only [traceGrowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  simp [imp_iff_not_or]

/-- A composite cannot inflate the certified divisor by supplying an
incorrect order candidate. -/
theorem traceGrowOK_dvd {n a s p : ℕ} [NeZero n] {qs : List ℕ}
    (hprod : qs.prod = n - 1) (hq : ∀ q ∈ qs, Nat.Prime q)
    (h : traceGrowOK n a s qs = true) (hp : p.Prime) (hpn : p ∣ n) : s ∣ p - 1 := by
  obtain ⟨hc, _, hd, ht⟩ := (traceGrowOK_iff ..).mp h
  have hn : 1 < n := hp.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos n) hpn)
  apply traceRadix_split_dvd (e := s) (dvd_refl s) _ hp hpn
  intro q hprime hqs
  have hm := (Nat.primeFactorsList_unique hprod hq).mem_iff.mpr
    ((Nat.mem_primeFactorsList_iff_dvd (Nat.sub_pos_of_lt hn).ne' hprime).mpr (hqs.trans hd))
  exact ⟨a, hc, ht q hm hqs⟩

/-- The actual order of a nonzero residue passes every relevant test. -/
theorem traceGrowOK_orderOf {n a : ℕ} [Fact n.Prime] {qs : List ℕ}
    (ha : 0 < a) (han : a < n) (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceGrowOK n a (orderOf (a : ZMod n)) qs = true := by
  have hp : n.Prime := Fact.out
  have hc := (Nat.coprime_of_lt_prime ha.ne' han hp).symm
  obtain ⟨ha0, he⟩ := traceSplitSeed_lift hc (dvd_refl n)
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hs := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp.one_lt)
  refine (traceGrowOK_iff ..).mpr ⟨hc, hs, hd, ?_⟩
  intro q hm hqs
  have hprime := hq q hm
  rw [traceRadixCheck_iff, ← he, trace_pair_two_iff ha0, isUnit_iff_ne_zero,
    sub_ne_zero, ne_eq, trace_pair_two_iff ha0]
  refine ⟨pow_orderOf_eq_one _, ?_⟩
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hs hqs) hprime.pos)
    (Nat.div_lt_self hs hprime.one_lt)

theorem traceGrowOK_prime {n a : ℕ} [Fact n.Prime] {qs : List ℕ}
    (ha : 0 < a) (han : a < n) (hprod : qs.prod = n - 1) (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceGrowOK n a (traceOrderCandidate n a qs) qs = true := by
  rw [traceOrderCandidate_eq ha han hprod hq]
  exact traceGrowOK_orderOf ha han hq

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceGrowOK_iff
#print axioms CompactDualSpectrum.traceGrowOK_dvd
#print axioms CompactDualSpectrum.traceGrowOK_orderOf
#print axioms CompactDualSpectrum.traceGrowOK_prime
