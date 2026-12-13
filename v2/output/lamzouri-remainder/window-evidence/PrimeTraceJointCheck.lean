import PrimeTraceJoint
import PrimeTraceOrder
import PrimeHarmonicP256

/-!
# Two traces certifying one harmonic order

Both traces return at r and neither returns at r/2 in any residue
characteristic. For each prime q dividing r, it suffices that at least
one trace avoids returning at r/q. Taking a gcd before testing
coprimality lets this choice depend on the prime factor of n.
-/

namespace CompactDualSpectrum

/-- The list includes multiplicities. Its entries require separate
primality proofs, as in the single-seed order check. -/
def traceJointCheck (n x y r : ℕ) (qs : List ℕ) : Bool :=
  decide (qs.prod = r) && decide (4 ∣ r) && decide (n % 2 = 1) &&
  decide (traceFast (x : ZMod n) r = 2) &&
  decide (traceFast (y : ZMod n) r = 2) &&
  decide (Nat.Coprime (traceFast (x : ZMod n) (r / 2) - 2).val n) &&
  decide (Nat.Coprime (traceFast (y : ZMod n) (r / 2) - 2).val n) &&
  qs.all fun q => decide (Nat.Coprime (Nat.gcd
    (traceFast (x : ZMod n) (r / q) - 2).val
    (traceFast (y : ZMod n) (r / q) - 2).val) n)

private theorem trace_return_dvd_iff {n p a : ℕ} [NeZero n]
    {K : Type*} [Field K] [CharP K p] (hpn : p ∣ n)
    {z : K} (hz : z ≠ 0) (ha : gaussianPair z = (a : K)) (k : ℕ) :
    p ∣ (traceFast (a : ZMod n) k - 2).val ↔ z ^ k = 1 := by
  let φ := ZMod.castHom hpn K
  rw [← CharP.cast_eq_zero_iff K p, ← map_natCast φ, ZMod.natCast_zmod_val,
    map_sub, map_ofNat, traceFast_map, map_natCast, ← ha, sub_eq_zero, trace_pair_two_iff hz]

/-- A passing joint check forces every prime factor to lie in the two
residue classes 1 and −1 modulo the common order. -/
theorem traceJointCheck_dvd {n x y r p : ℕ} [NeZero n] {qs : List ℕ}
    (hr : 0 < r) (hq : ∀ q ∈ qs, Nat.Prime q) (ht : traceJointCheck n x y r qs = true)
    (hp : p.Prime) (hpn : p ∣ n) : r ∣ p - 1 ∨ r ∣ p + 1 := by
  simp only [traceJointCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at ht
  obtain ⟨he, h4, ho, hxr, hyr, hxh, hyh, hs⟩ := ht
  have hp2 := lt_of_le_of_ne hp.two_le ((Nat.odd_iff.mpr ho).ne_two_of_dvd_nat hpn).symm
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨u, hu, hx⟩ := gaussianPair_exists (x : K)
  obtain ⟨v, hv, hy⟩ := gaussianPair_exists (y : K)
  have hu' := trace_return_dvd_iff hpn hu hx
  have hv' := trace_return_dvd_iff hpn hv hy
  apply trace_joint_dvd hp2 hr h4 (gaussianPair_order_dvd hp hu hx)
    (gaussianPair_order_dvd hp hv hy)
  · rw [← hu', hxr, sub_self, ZMod.val_zero]
    exact dvd_zero _
  · rw [← hv', hyr, sub_self, ZMod.val_zero]
    exact dvd_zero _
  · exact fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((hu' _).mpr h) hpn hxh
  · exact fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((hv' _).mpr h) hpn hyh
  · intro q hqp hqr
    have hm := (Nat.primeFactorsList_unique he hq).mem_iff.mpr
      ((Nat.mem_primeFactorsList_iff_dvd hr.ne' hqp).mpr hqr)
    by_cases ha : u ^ (r / q) = 1
    · exact Or.inr fun hb => Nat.not_coprime_of_dvd_of_dvd hp.one_lt
        (Nat.dvd_gcd ((hu' _).mpr ha) ((hv' _).mpr hb)) hpn (hs q hm)
    · exact Or.inl ha

theorem traceJointCheck_prime {n x y r : ℕ} {qs : List ℕ}
    (hn : 1 < n) (hr : n.sqrt + 1 < r) (hq : ∀ q ∈ qs, Nat.Prime q)
    (ht : traceJointCheck n x y r qs = true) : n.Prime := by
  haveI : NeZero n := ⟨by omega⟩
  by_contra hc
  have hp := Nat.minFac_prime hn.ne'
  have hle : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]
    exact Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hn) hc)
  rcases traceJointCheck_dvd (by omega) hq ht hp (Nat.minFac_dvd n) with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega

open GridComparison

/-- The supplied residues have complementary orders 404 and 12 modulo
1213. Their joint check succeeds at 1212, where both single checks fail. -/
theorem traceJointCheck_example :
    bR.toNat % 1213 = 788 ∧ xR % 1213 = 589 ∧
    traceOrderCheck 1213 788 404 [2, 2, 101] = true ∧
    traceOrderCheck 1213 589 12 [2, 2, 3] = true ∧
    traceOrderCheck 1213 788 1212 [2, 2, 3, 101] = false ∧
    traceOrderCheck 1213 589 1212 [2, 2, 3, 101] = false ∧
    traceJointCheck 1213 788 589 1212 [2, 2, 3, 101] = true := by
  decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceJointCheck_dvd
#print axioms CompactDualSpectrum.traceJointCheck_prime
#print axioms CompactDualSpectrum.traceJointCheck_example
