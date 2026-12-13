import PrimeEndomorphismP256

/-!
# Order-three scalar actions on a cyclic group

The scalar field here uses the group order nR. The geometric endomorphism
ring and the coordinate field use different arithmetic. Cauchy's theorem
gives existence without choosing a numerical representative of either root.
-/

namespace CompactDualSpectrum.GridComparison.P256

private theorem roots_from_order_three {K : Type*} [Field K] (c : K)
    (hc : orderOf c = 3) :
    c ≠ c^2 ∧ c ≠ 1 ∧ c^2 ≠ 1 ∧ c^3 = 1 ∧ (c^2)^3 = 1 ∧
    ∀ x : K, x^2 + x + 1 = 0 ↔ x = c ∨ x = c^2 := by
  have h1 : c ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    contradiction
  have h2 : c^2 ≠ 1 := by
    rw [Ne, ← orderOf_dvd_iff_pow_eq_one, hc]
    decide
  have h3 : c^3 = 1 := by rw [← hc, pow_orderOf_eq_one]
  have hd : c ≠ c^2 := by
    intro h
    apply h2
    linear_combination h3 + c * h
  have hq : c^2 + c + 1 = 0 := by
    apply (mul_eq_zero.mp (show (c - 1)*(c^2 + c + 1) = 0 by
      linear_combination h3)).resolve_left (sub_ne_zero.mpr h1)
  refine ⟨hd, h1, h2, h3, by rw [pow_right_comm, h3, one_pow], ?_⟩
  intro x
  have hf : x^2 + x + 1 = (x-c)*(x-c^2) := by
    linear_combination x * hq - h3
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exactly two primitive cube roots exist in the scalar field, assuming
the published P-256 group order is prime. -/
theorem two_scalar_roots (hn : nR.Prime) :
    ∃ c d : ZMod nR, c ≠ d ∧ c ≠ 1 ∧ d ≠ 1 ∧ c^3 = 1 ∧ d^3 = 1 ∧
      ∀ x : ZMod nR, x^2 + x + 1 = 0 ↔ x = c ∨ x = d := by
  letI : Fact nR.Prime := ⟨hn⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod nR)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hn]
    decide +kernel
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  exact ⟨u, (u : ZMod nR)^2, roots_from_order_three (u : ZMod nR) (orderOf_units.trans hu)⟩

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.two_scalar_roots
