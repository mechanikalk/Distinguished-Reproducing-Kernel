import PrimeTraceThirdCollision
import PrimeTraceStrip

/-!
# A third-index guard using a fresh reciprocal seed

For a prime modulus, a return to 2 at index 3k forces the response at k
to be 2 or −1. The two factors of the composite that mimics the P-256
half and third tables choose different responses for the split base 2.
The two differences then expose the factors by gcd.
-/

namespace CompactDualSpectrum

/-- Divide any known return index by three. This also applies after
earlier successful divisions, independently of how the seed was chosen. -/
theorem traceThird_of_return {n e : ℕ} [Fact n.Prime] {x : ZMod n}
    (hd : 3 ∣ e) (hret : traceFast x e = 2) :
    traceFast x (e / 3) = 2 ∨ traceFast x (e / 3) = -1 := by
  let y := traceFast x (e / 3)
  have h : traceFast y 3 = 2 := by
    unfold y
    rw [traceFast_comp_mod, Nat.div_mul_cancel hd, hret]
  have h3 : traceFast y 3 = y * (y * y - 2) - y := by
    unfold traceFast
    rw [traceLadder.eq_1]
    simp only [show 3 / 2 = 1 by decide]
    rw [traceLadder.eq_1]
    rfl
  rw [h3] at h
  have hf : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with hy | hy
  · exact Or.inl (sub_eq_zero.mp hy)
  · exact Or.inr (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hy))

/-- Query the split seed a + a⁻¹ at one third of n−1. -/
def traceThirdResponse (n a : ℕ) : ZMod n :=
  traceFast (traceSplitSeed n a : ZMod n) ((n - 1) / 3)

/-- Every coprime split base satisfies the prime-field restriction. -/
theorem traceThirdResponse_prime {n a : ℕ} (hp : n.Prime) (ha : a.Coprime n)
    (hd : 3 ∣ n - 1) : traceThirdResponse n a = 2 ∨ traceThirdResponse n a = -1 := by
  haveI : Fact n.Prime := ⟨hp⟩
  obtain ⟨hz, he⟩ := traceSplitSeed_lift ha (dvd_refl n)
  apply traceThird_of_return hd
  rw [← he, trace_pair_two_iff hz]
  exact ZMod.pow_card_sub_one_eq_one hz

/-- Use the split base 2 when n is odd and the third index exists. -/
def traceThirdGuard (n : ℕ) : Bool :=
  if n % 2 = 1 ∧ 3 ∣ n - 1 then
    let y := traceThirdResponse n 2
    decide (y = 2 ∨ y = -1)
  else true

theorem traceThirdGuard_prime {n : ℕ} (hp : n.Prime) : traceThirdGuard n = true := by
  unfold traceThirdGuard
  split
  · next h =>
    have hc : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact decide_eq_true (traceThirdResponse_prime hp hc h.2)
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem traceThirdComposite_response :
    traceThirdResponse traceThirdComposite 2 = 202270866173513 := by
  decide +kernel

theorem traceThirdGuard_rejects_composite : traceThirdGuard traceThirdComposite = false := by
  unfold traceThirdGuard
  rw [if_pos (by decide)]
  simp only [traceThirdComposite_response]
  decide +kernel

theorem traceThirdGuard_factors :
    (traceThirdResponse traceThirdComposite 2 - 2).val.gcd traceThirdComposite = 7111099 ∧
    (traceThirdResponse traceThirdComposite 2 + 1).val.gcd traceThirdComposite = 28444393 := by
  rw [traceThirdComposite_response]
  decide +kernel

/-- The fresh seed distinguishes two inputs with identical original tables. -/
theorem traceThirdGuard_distinguishes :
    traceThirdObservations GridComparison.pR = traceThirdObservations traceThirdComposite ∧
    traceThirdGuard GridComparison.pR = true ∧ traceThirdGuard traceThirdComposite = false :=
  ⟨traceThirdObservations_equal, traceThirdGuard_prime GridComparison.p256_field_prime,
    traceThirdGuard_rejects_composite⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceThird_of_return
#print axioms CompactDualSpectrum.traceThirdResponse_prime
#print axioms CompactDualSpectrum.traceThirdGuard_prime
#print axioms CompactDualSpectrum.traceThirdComposite_response
#print axioms CompactDualSpectrum.traceThirdGuard_rejects_composite
#print axioms CompactDualSpectrum.traceThirdGuard_factors
#print axioms CompactDualSpectrum.traceThirdGuard_distinguishes
