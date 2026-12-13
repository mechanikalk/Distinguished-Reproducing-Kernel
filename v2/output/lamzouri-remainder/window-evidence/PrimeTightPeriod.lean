import PrimeTightPrime
import PrimeThreeBounds
import PrimeThreeOddField
import PrimePlanePeriod

/-!
# Dimension forced by the period of doubling

A prime divisor q of the certified period defines a stride whose q-fold
iterate returns the base point, while one stride moves it. Descent keeps
the action projective over the coordinate field, so irreducibility of
the q-th cyclotomic polynomial forces at least q−1 coordinates.
-/

namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order scalar_return_iff finite_curve)
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Finite P256.E.Point := finite_curve

/-- The complex matrix may use entries outside the field of the representatives. -/
theorem period_bound {d q : ℕ} {K : Subfield ℂ} (hq : Nat.Prime q)
    (hd : q ∣ (nR - 1)/2) (hirr : Irreducible (Polynomial.cyclotomic q ↥K))
    (v : P256.E.Point → Fin d → ℂ) (hv : ∀ P j, v P j ∈ K)
    (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2:ℕ) • P)) :
    q - 1 ≤ d := by
  let f := fun P : P256.E.Point => (2:ℕ) • P
  have period (j : ℕ) : f^[j] basePoint = basePoint ↔ (nR - 1)/2 ∣ j := by
    unfold f
    rw [scalar_return_iff basePoint base_order, Nat.cast_ofNat,
      ← orderOf_dvd_iff_pow_eq_one, Plane.double_period]
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left (show 0 < q*k by rw [← hk]; decide)
  have hlt : k < (nR - 1)/2 := by
    rw [hk]
    exact lt_mul_of_one_lt_left hkpos hq.one_lt
  have hret := (period (k*q)).mpr (by rw [hk, Nat.mul_comm k q])
  have hmove : f^[k] basePoint ≠ basePoint :=
    fun h => hlt.not_ge (Nat.le_of_dvd hkpos ((period k).mp h))
  obtain ⟨B, y, c, hc, hr, hm, _⟩ :=
    Three.descended_cycle K v hv hn sep f 0 (nsmul_zero 2) basePoint (k*q) k hret hmove T step
  rw [pow_mul] at hr
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    prime_projective_min hq hirr (B^k) y c hc hr hm

#print axioms period_bound

end CompactDualSpectrum.Tight
