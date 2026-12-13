import PrimeTraceLadder
import PrimeCubicSeeds

/-!
# A return test for an arbitrary factored harmonic index

A least prime factor sees the same trace identities. In an algebraic
closure of its residue field, a nonzero reciprocal mode lifting that trace
has exact order r. Thus the factor is at least r - 1. Checking the proper
quotients by primes suffices, independent of how the index was found.
-/

namespace CompactDualSpectrum

/-- The factors include multiplicities. Their primality is checked separately.
The harmonic identities themselves use only modular arithmetic and gcds. -/
def traceOrderCheck (n x r : ℕ) (qs : List ℕ) : Bool :=
  decide (qs.prod = r) && decide (traceFast (x : ZMod n) r = 2) &&
    qs.all fun q => decide (Nat.Coprime (traceFast (x : ZMod n) (r/q) - 2).val n)

theorem traceOrderCheck_iff (n x r : ℕ) [NeZero n] (qs : List ℕ) :
    traceOrderCheck n x r qs = true ↔ qs.prod = r ∧ traceFast (x : ZMod n) r = 2 ∧
      ∀ q ∈ qs, IsUnit (traceFast (x : ZMod n) (r/q) - 2) := by
  have h (a : ZMod n) : a.val.Coprime n ↔ IsUnit a := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  simp only [traceOrderCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, h,and_assoc]

theorem trace_pair_two_iff {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (k : ℕ) :
    traceFast (gaussianPair z) k = 2 ↔ z^k = 1 := by
  rw [traceFast_pair hz, show (2 : K) = gaussianPair 1 by
    rw [gaussianPair, inv_one, one_add_one_eq_two],
    gaussianPair_eq_iff (pow_ne_zero _ hz) one_ne_zero, mul_one, or_self]

theorem traceOrderCheck_exact {n x r p : ℕ} [NeZero n] {qs : List ℕ}
    (hr : 0 < r) (hq : ∀ q ∈ qs, Nat.Prime q) (ht : traceOrderCheck n x r qs = true)
    {K : Type*} [Field K] [CharP K p] (hpn : p ∣ n)
    {z : K} (hz : z ≠ 0) (hx : gaussianPair z = (x : K)) : orderOf z = r := by
  obtain ⟨he, hall, hs⟩ := (traceOrderCheck_iff n x r qs).mp ht
  let φ := ZMod.castHom hpn K
  have eval (k : ℕ) : φ (traceFast (x : ZMod n) k) = traceFast (gaussianPair z) k := by
    rw [traceFast_map, map_natCast, hx]
  apply orderOf_eq_of_pow_and_pow_div_prime hr
  · rw [← trace_pair_two_iff hz, ← eval, hall, map_ofNat]
  · intro q hp hd
    have hm := (Nat.primeFactorsList_unique he hq).mem_iff.mpr
      ((Nat.mem_primeFactorsList_iff_dvd hr.ne' hp).mpr hd)
    have hu := ((hs q hm).map φ).ne_zero
    rwa [map_sub, map_ofNat, eval, sub_ne_zero, ne_eq, trace_pair_two_iff hz] at hu

theorem traceOrderCheck_prime {n x r : ℕ} {qs : List ℕ}
    (hn : 1 < n) (hr : n.sqrt + 1 < r) (hq : ∀ q ∈ qs, Nat.Prime q)
    (ht : traceOrderCheck n x r qs = true) : n.Prime := by
  haveI : NeZero n := ⟨by omega⟩
  by_contra h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hle : p ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]
    exact Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hn) h)
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨z, hz, hx⟩ := gaussianPair_exists (x : K)
  have ho := traceOrderCheck_exact (by omega : 0 < r) hq ht hpn hz hx
  rcases gaussianPair_order_dvd hp hz hx with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos p) h
    omega

/-- Each prime has a seed achieving order n-1. This is an existence
statement. It supplies no small upper bound for the first such seed. -/
theorem traceOrderCheck_exists {n : ℕ} (hp : n.Prime) :
    ∃ x : ℕ, x < n ∧ traceOrderCheck n x (n-1) (n-1).primeFactorsList = true := by
  haveI : Fact n.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod n)ˣ)
  have ho : orderOf (g : ZMod n) = n - 1 := by
    rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have h0 := g.ne_zero
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  refine ⟨(gaussianPair (g : ZMod n)).val, ZMod.val_lt _, ?_⟩
  rw [traceOrderCheck_iff, ZMod.natCast_zmod_val]
  refine ⟨Nat.prod_primeFactorsList h1.ne', (trace_pair_two_iff h0 _).mpr
    (ho ▸ pow_orderOf_eq_one (g : ZMod n)), ?_⟩
  intro q hq
  rw [isUnit_iff_ne_zero, sub_ne_zero, ne_eq, trace_pair_two_iff h0,
    ← orderOf_dvd_iff_pow_eq_one, ho]
  have hq' := Nat.prime_of_mem_primeFactorsList hq
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos
    (Nat.le_of_dvd h1 (Nat.dvd_of_mem_primeFactorsList hq)) hq'.pos)
    (Nat.div_lt_self h1 hq'.one_lt)

theorem traceOrder_size {n : ℕ} (hn : 5 ≤ n) : n.sqrt + 1 < n-1 := by
  have h : n.sqrt < n-2 := Nat.sqrt_lt.mpr (by
    have ha : 3 ≤ n-2 := by omega
    have := Nat.mul_le_mul_right (n-2) ha
    omega)
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceOrderCheck_iff
#print axioms CompactDualSpectrum.traceOrderCheck_exact
#print axioms CompactDualSpectrum.traceOrderCheck_prime
#print axioms CompactDualSpectrum.traceOrderCheck_exists
#print axioms CompactDualSpectrum.traceOrder_size
