import PrimeOrderBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical parameters for a short seed interval

Take b six above the floor of log₂ h, and fit k complete blocks of
width 2b into h. The four extra units in b+4 absorb the loss from the
last incomplete block.
-/

namespace CompactDualSpectrum

private theorem trace_seed_width {g : ℕ} (hg : 7 ≤ g) :
    2 * (g + 6) * (g + 6 + 4) ≤ 4 * 2 ^ g := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g hg ih =>
    rw [pow_succ]
    nlinarith

/-- An explicit choice of block width and count satisfying the size,
packing, coverage and error inequalities simultaneously. -/
theorem trace_seed_numbers {h : ℕ} (hh : 128 ≤ h) :
    ∃ b k : ℕ, 0 < b ∧ 0 < k ∧ 2 ^ (2 * b) ≤ 4096 * h ^ 2 ∧
      2 * b * k ≤ h ∧ h + 1 ≤ 2 * ((b + 4) * k) ∧
      2 ^ (b + 4) * k * (2 * b) ≤ 2 ^ (2 * b - 1) := by
  let b := h.log2 + 6
  let k := h / (2 * b)
  have hg : 7 ≤ h.log2 := (Nat.le_log2 (by omega : h ≠ 0)).mpr hh
  have hlo := Nat.log2_self_le (by omega : h ≠ 0)
  have hb : 0 < b := by unfold b; omega
  have hrem : 2 * b * k + h % (2 * b) = h := Nat.div_add_mod h (2 * b)
  have hlt : h % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
  have hk : 2 * b * k ≤ h := by omega
  have hnext : h < 2 * b * (k + 1) := by rw [mul_add, mul_one]; omega
  have hfit : b + 4 < 4 * (k + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * b)
    calc
      _ ≤ 4 * 2 ^ h.log2 := trace_seed_width hg
      _ ≤ 4 * h := Nat.mul_le_mul_left _ hlo
      _ < 4 * (2 * b * (k + 1)) := Nat.mul_lt_mul_of_pos_left hnext (by decide)
      _ = _ := by ring
  refine ⟨b, k, hb, by omega, ?_, hk, ?_, ?_⟩
  · have hb' : 2 ^ b ≤ 64 * h := by
      unfold b
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left 64 hlo
    rw [Nat.mul_comm 2 b, pow_mul]
    exact (Nat.pow_le_pow_left hb' 2).trans (by rw [mul_pow]; exact le_rfl)
  · exact (show h + 1 ≤ 2 * b * (k + 1) from hnext).trans (by nlinarith)
  · calc
      _ = 2 ^ (b + 4) * (2 * b * k) := by ring
      _ ≤ 2 ^ (b + 4) * 2 ^ (h.log2 + 1) :=
        Nat.mul_le_mul_left _ (hk.trans Nat.lt_log2_self.le)
      _ = 2 ^ (2 * b - 1) := by
        rw [← pow_add, show b + 4 + (h.log2 + 1) = 2 * b - 1 by unfold b; omega]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_seed_numbers
