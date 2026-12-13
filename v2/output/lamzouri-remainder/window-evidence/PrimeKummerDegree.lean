import PrimePairedStage

/-!
# Degree of the Kummer test

Take the first power of two strictly above the counting threshold
`(L - 1)^2 / 3`, where `L` is the bit length.
-/

namespace CompactDualSpectrum

def kummerExponent (n : ℕ) := (((aksBits n - 1) ^ 2) / 3).log2 + 1

def kummerDegree (n : ℕ) := 2 ^ kummerExponent n

theorem kummerDegree_bounds {n : ℕ} (h32 : 32 ≤ aksBits n) :
    1 < kummerDegree n ∧ (aksBits n - 1) ^ 2 < 3 * kummerDegree n ∧
      kummerDegree n ≤ (aksBits n) ^ 2 := by
  have hlo := Nat.pow_le_pow_left (show 31 ≤ aksBits n - 1 by omega) 2
  have hhi := Nat.pow_le_pow_left (Nat.sub_le (aksBits n) 1) 2
  let m := (aksBits n - 1) ^ 2 / 3
  have hne : m ≠ 0 := by unfold m; omega
  have hlt : m < kummerDegree n := Nat.lt_log2_self
  have hle : kummerDegree n ≤ 2 * m := by
    change 2 ^ (m.log2 + 1) ≤ 2 * m
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hne)
  unfold m at *
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummerDegree_bounds
