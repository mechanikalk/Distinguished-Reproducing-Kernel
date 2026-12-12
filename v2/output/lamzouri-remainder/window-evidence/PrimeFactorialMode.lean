import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

namespace CompactDualSpectrum

/-- A single factorial tests all possible least prime divisors below the cutoff. -/
theorem prime_iff_coprime_factorial {n b : ℕ} (hn : 1 < n)
    (hlo : n.sqrt ≤ b) (hhi : b < n) : n.Prime ↔ n.Coprime b.factorial := by
  refine ⟨fun hp => hp.coprime_factorial_of_lt hhi, fun hc => ?_⟩
  have hmin := (Nat.coprime_factorial_iff hn.ne').mp hc
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun d hd hds hdvd => ?_⟩
  exact hmin.not_ge ((Nat.minFac_le_of_dvd hd hdvd).trans (hds.trans hlo))

/-- Rounding the fourth root up to the next integer gives a valid square cutoff. -/
theorem fourth_root_cutoff {n : ℕ} (hn : 5 ≤ n) :
    n.sqrt ≤ (n.sqrt.sqrt + 1) ^ 2 ∧ (n.sqrt.sqrt + 1) ^ 2 < n := by
  refine ⟨(Nat.lt_succ_sqrt' n.sqrt).le, ?_⟩
  rw [Nat.pow_two]
  by_cases h : 3 ≤ n.sqrt
  · have hmul := Nat.mul_le_mul_right (n.sqrt - 1) (by omega : 2 ≤ n.sqrt - 1)
    have hlt : n.sqrt.sqrt < n.sqrt - 1 := Nat.sqrt_lt.mpr (by omega)
    exact lt_of_lt_of_le (Nat.mul_self_lt_mul_self_iff.mpr (by omega)) (Nat.sqrt_le n)
  · have hlt : n.sqrt.sqrt < 2 := Nat.sqrt_lt.mpr (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : n.sqrt.sqrt + 1 ≤ 2)
      (by omega : n.sqrt.sqrt + 1 ≤ 2)) hn

theorem prime_iff_coprime_fourth_root_factorial {n : ℕ} (hn : 5 ≤ n) :
    n.Prime ↔ n.Coprime ((n.sqrt.sqrt + 1) ^ 2).factorial :=
  prime_iff_coprime_factorial (by omega) (fourth_root_cutoff hn).1 (fourth_root_cutoff hn).2

/-- Split a factorial into consecutive blocks of length s. -/
theorem factorial_mul_eq_prod_blocks (s t : ℕ) :
    (s * t).factorial =
      ∏ j ∈ Finset.range t, ∏ i ∈ Finset.range s, (s * j + i + 1) := by
  rw [Nat.factorial_eq_prod_range_add_one]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, Finset.prod_range_succ]

/-- The gcd only needs the residue of the product of the block values modulo n. -/
theorem prime_iff_gcd_blocks_mod_eq_one {n : ℕ} (hn : 5 ≤ n) :
    let s := n.sqrt.sqrt + 1
    n.Prime ↔ Nat.gcd n
      ((∏ j ∈ Finset.range s, ∏ i ∈ Finset.range s, (s * j + i + 1)) % n) = 1 := by
  dsimp only
  rw [prime_iff_coprime_fourth_root_factorial hn, Nat.pow_two, factorial_mul_eq_prod_blocks,
    Nat.Coprime, Nat.gcd_rec n, Nat.gcd_comm _ n]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.prime_iff_coprime_factorial
#print axioms CompactDualSpectrum.fourth_root_cutoff
#print axioms CompactDualSpectrum.prime_iff_coprime_fourth_root_factorial
#print axioms CompactDualSpectrum.factorial_mul_eq_prod_blocks
#print axioms CompactDualSpectrum.prime_iff_gcd_blocks_mod_eq_one
