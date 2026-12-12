import PrimeDeterministic
import PrimeFastReject

/-!
# A deterministic primality decision for general inputs

This implements a variant of Agrawal, Kayal and Saxena, "PRIMES is in P"
(2004), doi 10.4007/annals.2004.160.781. The new order is the period on an
auxiliary finite character group. It need not be a large factor of n ± 1.

The accelerated wrapper adds a one-sided rejection test and uses exact
trial division directly if the square root is at most the fourth power
of the input length. The underlying AKS decision works without either.
-/

namespace CompactDualSpectrum

/-- A cheap failed Fermat test rejects immediately. For short inputs a bounded
trial sweep avoids the cost of constructing and powering cyclic polynomials. -/
def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else aksFastPass n &&
    (if n.sqrt ≤ aksBits n ^ 4 then aksTrial n n.sqrt else aksPrime n)

theorem fastPrime_iff (n : ℕ) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  split
  · next h => exact iff_of_false (by decide) (fun hp ↦ h.not_ge hp.two_le)
  · next h =>
    have htrial : aksTrial n n.sqrt = true ↔ n.Prime := by
      rw [aksTrial_iff, Nat.prime_def_le_sqrt, and_iff_right (le_of_not_gt h)]
    rw [Bool.and_eq_true]
    split <;> simp only [htrial, aksPrime_iff] <;> exact and_iff_right_of_imp aksFastPass_prime

/-- Signed inputs use the convention that primes are positive integers. -/
def fastPrimeInt (z : ℤ) : Bool := fastPrime z.toNat

theorem fastPrimeInt_iff (z : ℤ) :
    fastPrimeInt z = true ↔ ∃ p : ℕ, p.Prime ∧ z = (p : ℤ) := by
  rw [fastPrimeInt, fastPrime_iff]
  constructor
  · intro hp
    have := hp.two_le
    exact ⟨z.toNat, hp, by omega⟩
  · rintro ⟨p, hp, rfl⟩
    exact_mod_cast hp

/-- The selected modulus produces a long orbit on the dual cyclic group
for every n greater than one. This holds for every primitive root. -/
theorem aks_dual_orbit {n : ℕ} (hn : 1 < n)
    {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z (aksOrder n)) :
    aksThreshold n < (Set.range (fun j : ℕ ↦ z ^ (n ^ j))).ncard ∧
      (Set.range (fun j : ℕ ↦ z ^ (n ^ j))).ncard ≤ aksLimit n := by
  have ho := aks_order_gt hn
  obtain ⟨hr, hl, hc, _⟩ := aksOrder_spec hn
  haveI : NeZero (aksOrder n) := ⟨by omega⟩
  rw [frequency_orbit_ncard hr hc hz]
  exact ⟨ho, (orderOf_le_card_univ.trans_eq (ZMod.card _)).trans hl⟩

/-- Count all coefficient products if every shift is executed. Short-circuit
rejection can only reduce the number. Each convolution forms r sums of r terms. -/
def aksCoefficientProducts (n r : ℕ) [NeZero r] : ℕ :=
  ∑ a ∈ Finset.range r, aksConvolutions n r a * r ^ 2

theorem aksCoefficientProducts_le (n r : ℕ) [NeZero r] :
    aksCoefficientProducts n r ≤ 2 * aksBits n * r ^ 3 := by
  calc
    _ ≤ ∑ _a ∈ Finset.range r, (2 * aksBits n) * r ^ 2 :=
      Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_right _ (aksConvolutions_le n r a)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ r 2]
      ac_rfl

/-- A degree-sixteen polynomial in the input bit length bounds the
coefficient products in the full batch of cyclic polynomial checks. -/
theorem aks_polynomial_bound {n : ℕ} (hn : 1 < n) :
    letI : NeZero (aksOrder n) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (aksOrder_spec hn).1)⟩
    aksCoefficientProducts n (aksOrder n) ≤
      2 * aksBits n * (2 * (aksBits n *
        (4 * (aksBits n + aksThreshold n ^ 2) + aksThreshold n ^ 2))) ^ 3 := by
  obtain ⟨hr, hl, _⟩ := aksOrder_spec hn
  haveI : NeZero (aksOrder n) := ⟨by omega⟩
  exact (aksCoefficientProducts_le n _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3))

/-- The integer powers used during bisection have at most L² + 1 bits.
Midpoints are at most n and the largest checked exponent is L. -/
theorem aks_power_size {n x k : ℕ} (hx : x ≤ n) (hk : k ≤ aksBits n) :
    x ^ k ≤ 2 ^ (aksBits n ^ 2) := by
  rw [pow_two, pow_mul]
  exact (Nat.pow_le_pow_left (hx.trans (aks_bits_bound n)) k).trans
    (Nat.pow_le_pow_right (by positivity) hk)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.fastPrime_iff
#print axioms CompactDualSpectrum.fastPrimeInt_iff
#print axioms CompactDualSpectrum.aks_dual_orbit
#print axioms CompactDualSpectrum.aksCoefficientProducts_le
#print axioms CompactDualSpectrum.aks_polynomial_bound
#print axioms CompactDualSpectrum.aks_power_size
