import PrimeTraceOrder

/-!
# Complementary order witnesses from two trace seeds

For every prime divisor q of r, at least one mode must fail to return
at r/q. This certifies the least common multiple of their orders.
When four divides r and both fail at r/2, their orders are divisible
by four and hence must divide the same one of p−1 and p+1.
-/

namespace CompactDualSpectrum

/-- The product monoid packages complementary witnesses without
requiring either individual order to equal r. -/
theorem trace_joint_lcm {K : Type*} [Monoid K] {r : ℕ} (hr : 0 < r) {u v : K}
    (hur : u ^ r = 1) (hvr : v ^ r = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ r → u ^ (r/q) ≠ 1 ∨ v ^ (r/q) ≠ 1) :
    Nat.lcm (orderOf u) (orderOf v) = r := by
  rw [← Prod.orderOf_mk]
  apply orderOf_eq_of_pow_and_pow_div_prime hr (Prod.ext hur hvr)
  intro q hp hd he
  rcases hq q hp hd with h | h
  · exact h (congrArg Prod.fst he)
  · exact h (congrArg Prod.snd he)

/-- Without a common sign, the product of the two candidate orders
is still a multiple of the certified index. -/
theorem trace_joint_dvd_sq_sub_one {K : Type*} [Monoid K] {p r : ℕ} (hr : 0 < r)
    {u v : K} (hu : orderOf u ∣ p - 1 ∨ orderOf u ∣ p + 1)
    (hv : orderOf v ∣ p - 1 ∨ orderOf v ∣ p + 1)
    (hur : u ^ r = 1) (hvr : v ^ r = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ r → u ^ (r/q) ≠ 1 ∨ v ^ (r/q) ≠ 1) :
    r ∣ p ^ 2 - 1 := by
  have hf : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
  have hd {d : ℕ} (h : d ∣ p - 1 ∨ d ∣ p + 1) : d ∣ p ^ 2 - 1 := by
    rw [hf]
    exact h.elim (fun hm ↦ dvd_mul_of_dvd_right hm _) (fun hp ↦ dvd_mul_of_dvd_left hp _)
  rw [← trace_joint_lcm hr hur hvr hq]
  exact Nat.lcm_dvd (hd hu) (hd hv)

/-- Nonreturn at the half index forces the cofactor to be odd. -/
theorem trace_four_dvd_order {K : Type*} [Monoid K] {r : ℕ} (h4 : 4 ∣ r) {u : K}
    (hur : u ^ r = 1) (hu2 : u ^ (r/2) ≠ 1) : 4 ∣ orderOf u := by
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hur
  have ho : Odd k := by
    rw [Nat.odd_iff]
    by_contra he
    obtain ⟨m, hm⟩ : 2 ∣ k := by omega
    apply hu2
    rw [hk, hm, mul_left_comm, Nat.mul_div_cancel_left _ Nat.two_pos, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hc : Nat.Coprime 4 k := ho.coprime_two_left.pow_left 2
  exact hc.dvd_of_dvd_mul_right (hk ▸ h4)

/-- The common factor of four synchronizes the two signs. Thus a
joint order r gives the same p ≥ r−1 bound as a single full-order mode. -/
theorem trace_joint_dvd {K : Type*} [Field K] {p r : ℕ}
    (hp : 2 < p) (hr : 0 < r) (h4 : 4 ∣ r) {u v : K}
    (hu : orderOf u ∣ p - 1 ∨ orderOf u ∣ p + 1)
    (hv : orderOf v ∣ p - 1 ∨ orderOf v ∣ p + 1)
    (hur : u ^ r = 1) (hvr : v ^ r = 1)
    (hu2 : u ^ (r/2) ≠ 1) (hv2 : v ^ (r/2) ≠ 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ r → u ^ (r/q) ≠ 1 ∨ v ^ (r/q) ≠ 1) :
    r ∣ p - 1 ∨ r ∣ p + 1 := by
  have hu4 := trace_four_dvd_order h4 hur hu2
  have hv4 := trace_four_dvd_order h4 hvr hv2
  rw [← trace_joint_lcm hr hur hvr hq]
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (Nat.lcm_dvd hu hv)
  · have hm := hu4.trans hu
    have hp' := hv4.trans hv
    omega
  · have hp' := hu4.trans hu
    have hm := hv4.trans hv
    omega
  · exact Or.inr (Nat.lcm_dvd hu hv)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_joint_lcm
#print axioms CompactDualSpectrum.trace_joint_dvd_sq_sub_one
#print axioms CompactDualSpectrum.trace_four_dvd_order
#print axioms CompactDualSpectrum.trace_joint_dvd
