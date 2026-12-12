import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

namespace CompactDualSpectrum

/-- Below the square-root cutoff the original shifts and their reciprocals overlap
only at 1. Omit that reciprocal to count every shift exactly once. -/
theorem reciprocal_shift_set (K : Type*) [Field K] {s p : ℕ} [CharP K p]
    (hs : 1 ≤ s) (hsp : s ^ 2 < p) :
    ∃ A : Finset K, A.card = 2 * s - 1 ∧ ∀ a ∈ A,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ s ∧ (k : K) ≠ 0 ∧ (a = (k : K) ∨ a = (k : K)⁻¹) := by
  classical
  have hsmall : s < p := lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) s) hsp
  have hinj {i j : ℕ} (hi : i < p) (hj : j < p) (he : (i : K) = j) : i = j := by
    rwa [CharP.cast_eq_iff_mod_eq K p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  have hnz {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ s) : (k : K) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hk ((CharP.cast_eq_zero_iff K p k).mp he)
    omega
  let B := (Finset.Icc 1 s).image (fun i : ℕ => (i : K))
  let C := (Finset.Icc 2 s).image (fun i : ℕ => (i : K)⁻¹)
  have hB : B.card = (Finset.Icc 1 s).card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj he
    exact hinj ((Finset.mem_Icc.mp hi).2.trans_lt hsmall)
      ((Finset.mem_Icc.mp hj).2.trans_lt hsmall) he
  have hC : C.card = (Finset.Icc 2 s).card := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj he
    exact hinj ((Finset.mem_Icc.mp hi).2.trans_lt hsmall)
      ((Finset.mem_Icc.mp hj).2.trans_lt hsmall) (inv_injective he)
  have hdis : Disjoint B C := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hc
    obtain ⟨hi1, his⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj2, hjs⟩ := Finset.mem_Icc.mp hj
    have hprod : i * j < p := (Nat.mul_le_mul his hjs).trans_lt (by rwa [← pow_two])
    have hprod1 : i * j = 1 := by
      apply hinj hprod (by omega)
      rw [Nat.cast_mul, Nat.cast_one, ← he, inv_mul_cancel₀ (hnz (by omega) hjs)]
    have := Nat.le_mul_of_pos_left j hi1
    omega
  refine ⟨B ∪ C, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hB, hC, Nat.card_Icc, Nat.card_Icc]
    omega
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
      exact ⟨k, hlo, hhi, hnz hlo hhi, Or.inl rfl⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
      exact ⟨k, by omega, hhi, hnz (by omega) hhi, Or.inr rfl⟩

/-- The reciprocal shift count covers the exponent budget even after integer rounding. -/
theorem reduced_budget {n L T U : ℕ} (hn : 1 < n) (hL : n < 2 ^ L) (hT : L ^ 2 < T)
    (hU : T ≤ U) :
    L * T.sqrt < T ∧ n ^ T.sqrt < 2 ^ (L * T.sqrt) ∧
      L * T.sqrt ≤ 2 * ((L * U.sqrt) / 2 + 1) - 1 := by
  have hLp : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hL
    omega
  have hls := Nat.le_sqrt'.mpr hT.le
  have hpos := hLp.trans_le hls
  refine ⟨?_, ?_, ?_⟩
  · rcases hls.eq_or_lt with h | h
    · rwa [← h, ← pow_two]
    · exact (Nat.mul_lt_mul_of_pos_right h hpos).trans_le (Nat.sqrt_le T)
  · rw [pow_mul]
    exact Nat.pow_lt_pow_left hL hpos.ne'
  · have := Nat.mul_le_mul_left L (Nat.sqrt_le_sqrt hU)
    omega

/-- With four choices per digit, half the degree budget supplies enough products.
The last inequality accounts for taking reciprocal pairs and rounding the shift count. -/
theorem quarter_budget {n L T U : ℕ} (hn : 1 < n) (hL : n < 2 ^ L) (h6 : 6 ≤ L)
    (hT : (L - 1) ^ 2 < T) (hU : T ≤ U) :
    let k := L * T.sqrt / 2 + 1
    3 * k < 2 * T ∧ 2 * n ^ T.sqrt < 4 ^ k ∧
      k ≤ 2 * ((L * U.sqrt + 2) / 4 + 1) - 1 := by
  have hls := Nat.le_sqrt'.mpr hT.le
  have hs : 5 ≤ T.sqrt := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right T.sqrt (by omega : L ≤ T.sqrt + 1)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hsq := Nat.sqrt_le T
    have h5 := Nat.mul_le_mul_right T.sqrt hs
    omega
  · calc
      2 * n ^ T.sqrt < 2 * (2 ^ L) ^ T.sqrt :=
        Nat.mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hL (le_trans (by decide : 0 ≤ 1) hn.le) (by omega)) (by decide)
      _ = 2 ^ (L * T.sqrt + 1) := by rw [pow_succ', pow_mul]
      _ ≤ 2 ^ (2 * (L * T.sqrt / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 ^ (L * T.sqrt / 2 + 1) := by rw [pow_mul]; rfl
  · have := Nat.mul_le_mul_left L (Nat.sqrt_le_sqrt hU)
    omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.reciprocal_shift_set
#print axioms CompactDualSpectrum.reduced_budget
#print axioms CompactDualSpectrum.quarter_budget
