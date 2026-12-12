import PrimeOrbitCollision
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

/-!
For `n = p * q`, taking `q` and `p` as generators preserves the residue orbit
when `n` is coprime to the modulus. In the square of exponents from zero to
`s`, every product is now at most `q ^ s * p ^ s = n ^ s`.
-/

namespace CompactDualSpectrum

/-- All orbit residues are units if the modulus is coprime to the candidate. -/
theorem orbit_le_totient {n p r : ℕ} (hr : 1 < r) (hp : p ∣ n) (hc : n.Coprime r) :
    (primePowerOrbit n p r).ncard ≤ r.totient := by
  haveI : NeZero r := ⟨by omega⟩
  have hu (x : primePowerOrbit n p r) : IsUnit (x.val : ZMod r) := by
    obtain ⟨x, ⟨i, j⟩, rfl⟩ := x
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact (((ZMod.isUnit_iff_coprime n r).mpr hc).pow i).mul
      (((ZMod.isUnit_iff_coprime p r).mpr (hc.of_dvd_left hp)).pow j)
  let f : primePowerOrbit n p r → (ZMod r)ˣ := fun x ↦ (hu x).unit
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    simpa only [f, IsUnit.unit_spec] using congrArg Units.val h
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
  exact h

private theorem orbit_subset_of_mul_pow {n p q r : ℕ} (k : ℕ)
    (h : (q : ZMod r) = n * (p : ZMod r) ^ k) :
    primePowerOrbit q p r ⊆ primePowerOrbit n p r := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ⟨(i, k * i + j), ?_⟩
  simp only [Nat.cast_mul, Nat.cast_pow, h, mul_pow, pow_add, pow_mul, mul_assoc]

/-- Dividing the first generator by the second leaves the full orbit unchanged. -/
theorem reduced_orbit_eq {n p q r : ℕ} (hnq : n = p * q) (hr : 1 < r)
    (hc : n.Coprime r) : primePowerOrbit q p r = primePowerOrbit n p r := by
  haveI : NeZero r := ⟨by omega⟩
  have hpn : p ∣ n := ⟨q, hnq⟩
  have hu := (ZMod.isUnit_iff_coprime p r).mpr (hc.of_dvd_left hpn)
  have ho := hu.isOfFinOrder.orderOf_pos
  apply Set.Subset.antisymm
  · apply orbit_subset_of_mul_pow (orderOf (p : ZMod r) - 1)
    rw [hnq, Nat.cast_mul, mul_comm (p : ZMod r), mul_assoc, ← pow_succ',
      Nat.sub_add_cancel ho, pow_orderOf_eq_one, mul_one]
  · apply orbit_subset_of_mul_pow 1
    rw [hnq, Nat.cast_mul, pow_one, mul_comm]

/-- Equality with unequal exponents of `q` would force `q` to divide
a power of `p`. Then `n = p * q` would also be a power of `p`. -/
theorem reduced_pair_injective {n p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hnq : n = p * q) (hpow : ¬ ∃ k : ℕ, n = p ^ k) {i j u v : ℕ}
    (he : q ^ i * p ^ j = q ^ u * p ^ v) : i = u ∧ j = v := by
  have no_lt {a b c d : ℕ} (hab : a < b) (h : q ^ a * p ^ c = q ^ b * p ^ d) : False := by
    have hd : q ∣ p ^ c := by
      rw [← Nat.add_sub_of_le hab.le, pow_add, mul_assoc] at h
      rw [Nat.mul_left_cancel (Nat.pow_pos hq) h]
      exact dvd_mul_of_dvd_left (dvd_pow_self q (Nat.sub_pos_of_lt hab).ne') _
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact hpow ⟨k + 1, by rw [hnq, hk, pow_succ']⟩
  have hi : i = u := by
    rcases lt_trichotomy i u with h | h | h
    · exact (no_lt h he).elim
    · exact h
    · exact (no_lt h he.symm).elim
  subst u
  exact ⟨rfl, (Nat.pow_right_inj hp.one_lt).mp (Nat.mul_left_cancel (Nat.pow_pos hq) he)⟩

/-- A square of side `⌊√T⌋ + 1` over the reduced generators gives two
distinct integer values with the same residue, both at most `n ^ ⌊√T⌋`. -/
theorem reduced_collision {n p q r : ℕ} (hp : p.Prime) (hnq : n = p * q)
    (hpow : ¬ ∃ k : ℕ, n = p ^ k) (hr : 1 < r) (hc : n.Coprime r) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ^ (primePowerOrbit n p r).ncard.sqrt ∧
      (a : ZMod r) = (b : ZMod r) ∧ (∃ i j : ℕ, a = q ^ i * p ^ j) ∧
      (∃ i j : ℕ, b = q ^ i * p ^ j) := by
  classical
  haveI : NeZero r := ⟨by omega⟩
  have hq : 0 < q := by
    by_contra! h
    rw [hnq, Nat.eq_zero_of_le_zero h, mul_zero, Nat.coprime_zero_left] at hc
    exact hr.ne hc.symm
  let T := (primePowerOrbit n p r).ncard
  let I := Fin (T.sqrt + 1)
  let v : I × I → ℕ := fun x ↦ q ^ x.1.val * p ^ x.2.val
  let f : I × I → primePowerOrbit q p r :=
    fun x ↦ ⟨(v x : ZMod r), (x.1.val, x.2.val), rfl⟩
  have hcard : Fintype.card (primePowerOrbit q p r) < Fintype.card (I × I) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, reduced_orbit_eq hnq hr hc,
      Fintype.card_prod]
    simp only [I, Fintype.card_fin]
    exact Nat.lt_succ_sqrt T
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hv : v x ≠ v y := by
    intro h
    obtain ⟨h₁, h₂⟩ := reduced_pair_injective hp hq hnq hpow h
    exact hne (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  have hmod : (v x : ZMod r) = (v y : ZMod r) := congrArg Subtype.val he
  have hrep (w : I × I) : ∃ i j : ℕ, v w = q ^ i * p ^ j := ⟨w.1.val, w.2.val, rfl⟩
  have hb (w : I × I) : v w ≤ n ^ T.sqrt := by
    calc
      v w ≤ q ^ T.sqrt * p ^ T.sqrt :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_of_lt_succ w.1.isLt))
          (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ w.2.isLt))
      _ = n ^ T.sqrt := by rw [← mul_pow, mul_comm q p, ← hnq]
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨v x, v y, h, hb y, hmod, hrep x, hrep y⟩
  · exact ⟨v y, v x, h, hb x, hmod.symm, hrep y, hrep x⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.orbit_le_totient
#print axioms CompactDualSpectrum.reduced_orbit_eq
#print axioms CompactDualSpectrum.reduced_pair_injective
#print axioms CompactDualSpectrum.reduced_collision
