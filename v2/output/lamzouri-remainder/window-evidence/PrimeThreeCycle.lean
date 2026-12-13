import PrimeTransportPeriods
import PrimeTransportGenerator

/-!
# Existence of a scalar action with a sixteen-cycle

Cyclicity of the units modulo the verified prime group order supplies an
element of each order dividing nR - 1. The return criterion transfers its
period to the orbit of the base point. No particular scalar is evaluated.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩

/-- Every divisor of the size of the unit group occurs as an exact period. -/
theorem exists_scalar_period (d : ℕ) (hd : d ∣ nR - 1) :
    ∃ k : ℕ, (k : ZMod nR) ≠ 0 ∧ ∀ j : ℕ,
      (fun P : P256.E.Point => k • P)^[j] basePoint = basePoint ↔ d ∣ j := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod nR)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime order_prime] at hg
  have hg0 : orderOf g ≠ 0 := hg.symm ▸ (Nat.sub_pos_of_lt order_prime.one_lt).ne'
  obtain ⟨u, hu⟩ : ∃ u : (ZMod nR)ˣ, orderOf u = d :=
    ⟨_, orderOf_pow_orderOf_div hg0 (hg.symm ▸ hd)⟩
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (u : ZMod nR)
  refine ⟨k, hk.symm ▸ u.ne_zero, ?_⟩
  intro j
  rw [scalar_return_iff basePoint base_order, hk, ← orderOf_dvd_iff_pow_eq_one, orderOf_units, hu]

/-- Some nonzero scalar returns the base point at step sixteen and misses it at step eight. -/
theorem sixteen_scalar :
    ∃ k : ℕ, (k : ZMod nR) ≠ 0 ∧
      (fun P : P256.E.Point => k • P)^[16] basePoint = basePoint ∧
      (fun P : P256.E.Point => k • P)^[8] basePoint ≠ basePoint := by
  obtain ⟨k, hk, h⟩ := exists_scalar_period 16 (by decide +kernel)
  exact ⟨k, hk, (h 16).mpr dvd_rfl, mt (h 8).mp (by decide)⟩

#print axioms exists_scalar_period
#print axioms sixteen_scalar

end CompactDualSpectrum.Three
