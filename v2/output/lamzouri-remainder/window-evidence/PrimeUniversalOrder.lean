import PrimeOrderBound

namespace CompactDualSpectrum

private theorem sq_le_two_pow {E : ℕ} (hE : 4 ≤ E) : E ^ 2 ≤ 2 ^ E := by
  induction E, hE using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    have hmul := Nat.mul_le_mul_left k hk
    rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]
    rw [pow_two] at ih ⊢
    omega

/-- Every n greater than one admits a coprime auxiliary modulus of polynomial size
for which the first D positive powers of n all avoid 1.

The extra factor n^E absorbs every prime power in the search window whose prime
divides n. A prime power missing from the enlarged product is therefore coprime to n. -/
theorem exists_coprime_order_modulus {n L D : ℕ} (hn : 2 ≤ n) (hL : n ≤ 2 ^ L) (hD : 1 ≤ D) :
    ∃ r : ℕ, 1 < r ∧ r ≤ 2 * (L * (4 * (L + D ^ 2) + D ^ 2)) ∧ n.Coprime r ∧
      ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1 := by
  let E := 4 * (L + D ^ 2)
  let P := ∏ k ∈ Finset.Icc 1 D, (n ^ k - 1)
  have hpos : ∀ k ∈ Finset.Icc 1 D, 0 < n ^ k - 1 := by
    intro k hk
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (show 1 < n from hn)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1))
  have hP : 0 < n ^ E * P := Nat.mul_pos (Nat.pow_pos (by omega)) (Finset.prod_pos hpos)
  have hprod : P < n ^ (D ^ 2) := by
    calc
      P < ∏ _ ∈ Finset.Icc 1 D, n ^ D := by
        refine Finset.prod_lt_prod_of_nonempty hpos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩
        intro k hk
        exact lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by omega)) (by decide))
          (Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp hk).2)
      _ = n ^ (D ^ 2) := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, pow_two]
  have hlt : n ^ E * P < 2 ^ (L * (E + D ^ 2)) := by
    calc
      n ^ E * P < n ^ E * n ^ (D ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hprod (Nat.pow_pos (by omega))
      _ = n ^ (E + D ^ 2) := (pow_add _ _ _).symm
      _ ≤ (2 ^ L) ^ (E + D ^ 2) := Nat.pow_le_pow_left hL _
      _ = 2 ^ (L * (E + D ^ 2)) := (pow_mul _ _ _).symm
  obtain ⟨p, e, hp, he, hb, hnd⟩ := exists_small_prime_power_nondivisor hP hlt
  have heE : e ≤ E := by
    have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le _
      _ ≤ 2 * (L * (E + D ^ 2)) := hb
      _ ≤ 2 * (L * (E + E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4 * L * E := by ring
      _ ≤ E ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ E := sq_le_two_pow (by omega)
  have hpn : ¬ p ∣ n := fun hd =>
    hnd (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd_of_le hd heE) P)
  refine ⟨p ^ e, one_lt_pow₀ hp.one_lt he.ne', hb,
    (hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right e, ?_⟩
  intro k hk hkD hdiv
  exact hnd (dvd_mul_of_dvd_right (dvd_trans hdiv
    (Finset.dvd_prod_of_mem (fun i => n ^ i - 1) (Finset.mem_Icc.mpr ⟨hk, hkD⟩))) _)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.exists_coprime_order_modulus
