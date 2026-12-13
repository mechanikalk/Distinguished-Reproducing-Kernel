import PrimeTraceOrder

/-!
# Certifying prime-power components of a trace order

A return at e and a nonreturn at e/q in every residue field force the
entire q-part of e into the order. This can be tested independently for
each prime q of interest, without factoring the rest of e.
-/

namespace CompactDualSpectrum

/-- Test one prime component. The caller supplies primality of q and
divisibility of the desired component into e. -/
def traceRadixCheck (n x e q : ℕ) : Bool :=
  decide (traceFast (x : ZMod n) e = 2) &&
    decide (Nat.Coprime (traceFast (x : ZMod n) (e / q) - 2).val n)

theorem traceRadixCheck_iff (n x e q : ℕ) [NeZero n] :
    traceRadixCheck n x e q = true ↔ traceFast (x : ZMod n) e = 2 ∧
      IsUnit (traceFast (x : ZMod n) (e / q) - 2) := by
  rw [traceRadixCheck, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- The gcd in the test guarantees nonreturn separately at each prime divisor. -/
theorem traceRadixCheck_order {n x e q p : ℕ} [NeZero n]
    (ht : traceRadixCheck n x e q = true) {K : Type*} [Field K] [CharP K p]
    (hpn : p ∣ n) {z : K} (hz : z ≠ 0) (hx : gaussianPair z = (x : K)) :
    orderOf z ∣ e ∧ ¬ orderOf z ∣ e / q := by
  obtain ⟨he, hu⟩ := (traceRadixCheck_iff ..).mp ht
  let φ := ZMod.castHom hpn K
  have eval (k : ℕ) : φ (traceFast (x : ZMod n) k) = traceFast (gaussianPair z) k := by
    rw [traceFast_map, map_natCast, hx]
  constructor
  · rw [orderOf_dvd_iff_pow_eq_one, ← trace_pair_two_iff hz, ← eval, he, map_ofNat]
  · have h := (hu.map φ).ne_zero
    rwa [map_sub, map_ofNat, eval, sub_ne_zero, ne_eq, trace_pair_two_iff hz,
      ← orderOf_dvd_iff_pow_eq_one] at h

/-- For each q dividing d, a divisor common to e and m fails to divide
e/q. The cofactor of gcd(e,m) in e must then be coprime to d. -/
private theorem traceRadix_factor {d e m : ℕ} (hd : d ∣ e)
    (ht : ∀ q : ℕ, q.Prime → q ∣ d → ∃ r : ℕ, r ∣ e ∧ r ∣ m ∧ ¬ r ∣ e / q) :
    d ∣ m := by
  let g := Nat.gcd e m
  obtain ⟨u, hu⟩ : g ∣ e := Nat.gcd_dvd_left _ _
  have hc : d.Coprime u := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hp, hq⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨hqd, hqu⟩ := Nat.dvd_gcd_iff.mp hq
    obtain ⟨r, hre, hrm, hmiss⟩ := ht q hp hqd
    obtain ⟨v, hv⟩ := hqu
    apply hmiss
    apply (Nat.dvd_gcd hre hrm).trans
    change g ∣ e / q
    rw [hu, hv, mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _
  have hgd : d ∣ g := hc.dvd_of_dvd_mul_right (hu ▸ hd)
  exact hgd.trans (Nat.gcd_dvd_right e m)

/-- With a common seed the entire certified part has one Frobenius sign
at each prime divisor. No lower bound on d is needed. -/
theorem traceRadix_dvd {n x e d p : ℕ} [NeZero n] (hd : d ∣ e)
    (ht : ∀ q : ℕ, q.Prime → q ∣ d → traceRadixCheck n x e q = true)
    (hp : p.Prime) (hpn : p ∣ n) : d ∣ p - 1 ∨ d ∣ p + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨z, hz, hx⟩ := gaussianPair_exists (x : K)
  have horder : d ∣ orderOf z := by
    apply traceRadix_factor hd
    intro q hq hqd
    obtain ⟨he, hne⟩ := traceRadixCheck_order (ht q hq hqd) hpn hz hx
    exact ⟨orderOf z, he, dvd_refl _, hne⟩
  exact (gaussianPair_order_dvd hp hz hx).imp horder.trans horder.trans

/-- A single test at q recovers every power q^k dividing the index. -/
theorem traceRadixCheck_dvd {n x e q k p : ℕ} [NeZero n] (hq : q.Prime)
    (hd : q ^ k ∣ e) (ht : traceRadixCheck n x e q = true)
    (hp : p.Prime) (hpn : p ∣ n) : q ^ k ∣ p - 1 ∨ q ^ k ∣ p + 1 := by
  refine traceRadix_dvd (x := x) hd ?_ hp hpn
  intro r hr hrd
  rwa [(Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrd)]

/-- Different seeds may have opposite Frobenius signs. Their certified
components all divide the product (p - 1)(p + 1). -/
theorem traceRadix_mixed_dvd {n e d p : ℕ} [NeZero n] (hd : d ∣ e)
    (ht : ∀ q : ℕ, q.Prime → q ∣ d → ∃ x : ℕ, traceRadixCheck n x e q = true)
    (hp : p.Prime) (hpn : p ∣ n) : d ∣ p ^ 2 - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  apply traceRadix_factor hd
  intro q hq hqd
  obtain ⟨x, hx⟩ := ht q hq hqd
  obtain ⟨z, hz, he⟩ := gaussianPair_exists (x : K)
  obtain ⟨hr, hne⟩ := traceRadixCheck_order hx hpn hz he
  refine ⟨orderOf z, hr, ?_, hne⟩
  rw [show p ^ 2 - 1 = (p + 1) * (p - 1) by simpa using Nat.sq_sub_sq p 1]
  exact (gaussianPair_order_dvd hp hz he).elim
    (fun h => dvd_mul_of_dvd_right h _) (fun h => dvd_mul_of_dvd_left h _)

/-- Pair a unit modulo n with its inverse. Coprimality is checked separately. -/
def traceSplitSeed (n a : ℕ) : ℕ :=
  let z := (a : ZMod n)
  (z + z⁻¹).val

theorem traceSplitSeed_lift {n a p : ℕ} [NeZero n] [Fact p.Prime]
    (ha : a.Coprime n) (hpn : p ∣ n) :
    (a : ZMod p) ≠ 0 ∧ gaussianPair (a : ZMod p) = (traceSplitSeed n a : ZMod p) := by
  let φ := ZMod.castHom hpn (ZMod p)
  have h : (a : ZMod p) * φ ((a : ZMod n)⁻¹) = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg φ (ZMod.coe_mul_inv_eq_one a ha)
  refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
  rw [gaussianPair, inv_eq_of_mul_eq_one_right h, ← map_natCast φ (traceSplitSeed n a)]
  simp only [traceSplitSeed, ZMod.natCast_zmod_val, map_add, map_natCast]

/-- Split seeds can vary independently over q. Their lifts are all
prime-field units, so the certified part divides p - 1. -/
theorem traceRadix_split_dvd {n e d p : ℕ} [NeZero n] (hd : d ∣ e)
    (ht : ∀ q : ℕ, q.Prime → q ∣ d →
      ∃ a : ℕ, a.Coprime n ∧ traceRadixCheck n (traceSplitSeed n a) e q = true)
    (hp : p.Prime) (hpn : p ∣ n) : d ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply traceRadix_factor hd
  intro q hq hqd
  obtain ⟨a, ha, hx⟩ := ht q hq hqd
  obtain ⟨ha0, he⟩ := traceSplitSeed_lift ha hpn
  obtain ⟨hr, hne⟩ := traceRadixCheck_order hx hpn ha0 he
  exact ⟨_, hr, orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0), hne⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceRadixCheck_iff
#print axioms CompactDualSpectrum.traceRadixCheck_order
#print axioms CompactDualSpectrum.traceRadix_dvd
#print axioms CompactDualSpectrum.traceRadixCheck_dvd
#print axioms CompactDualSpectrum.traceRadix_mixed_dvd
#print axioms CompactDualSpectrum.traceSplitSeed_lift
#print axioms CompactDualSpectrum.traceRadix_split_dvd
