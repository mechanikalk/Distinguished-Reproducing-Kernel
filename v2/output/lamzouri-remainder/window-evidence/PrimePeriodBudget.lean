import PrimePublishedCount
import Mathlib.Tactic.Linarith

/-!
# A digit budget at Gaussian-period degree d

The complementary collision square has side floor(sqrt(2d)) + 1.
The degree bound and count below use only the bit length, including all
integer rounding. The reference is Proposition 2.8 of Lenstra and
Pomerance, "Primality testing with Gaussian periods" (author preprint).
-/

namespace CompactDualSpectrum

/-- Number of linear factors used in the digit count. -/
def periodChecks (L d : ℕ) : ℕ := L * (2 * d).sqrt / 4 + 2

/-- The number of shifted identities in Proposition 2.8. -/
noncomputable def lpChecks (n d : ℕ) : ℕ :=
  ⌊Real.sqrt ((d : ℝ) / 3) * Real.logb 2 (n : ℝ)⌋₊

private theorem period_side {L d : ℕ} (h32 : 32 ≤ L) (hd : (L - 1) ^ 2 < 3 * d) :
    25 ≤ (2 * d).sqrt := by
  have hsq := Nat.pow_le_pow_left (show 31 ≤ L - 1 by omega) 2
  apply Nat.le_sqrt.mpr
  omega

/-- At least half the base-four digit vectors have degree less than d.
Even the squared collision bound is strictly smaller than the square
of the resulting count. -/
theorem period_budget {n L d : ℕ} (hn : 1 < n) (hL : n < 2 ^ L)
    (h32 : 32 ≤ L) (hd : (L - 1) ^ 2 < 3 * d) :
    3 * periodChecks L d < 2 * d ∧
      4 * n ^ (2 * d).sqrt < (4 ^ periodChecks L d) ^ 2 := by
  let B := (2 * d).sqrt
  have hB : 25 ≤ B := period_side h32 hd
  constructor
  · have hsq : B * B ≤ 2 * d := Nat.sqrt_le _
    have hlin := Nat.mul_le_mul_right B hB
    have hmid := two_mul_le_add_sq (L - 1) B
    rw [mul_assoc, sq B] at hmid
    have he : L * B = (L - 1) * B + B := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ L by omega)]
    change 3 * (L * B / 4 + 2) < 2 * d
    omega
  · calc
      4 * n ^ B < 4 * (2 ^ L) ^ B := Nat.mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hL (le_trans (by decide : 0 ≤ 1) hn.le) (by omega)) (by decide)
      _ = 2 ^ (2 + L * B) := by rw [pow_add, pow_mul]; rfl
      _ ≤ 2 ^ (2 * (periodChecks L d * 2)) := by
        apply Nat.pow_le_pow_right (by decide)
        change 2 + L * B ≤ 2 * ((L * B / 4 + 2) * 2)
        omega
      _ = (4 ^ periodChecks L d) ^ 2 := by rw [pow_mul, pow_mul]; rfl

private theorem lower_reference {n d : ℕ} :
    2 * (2 * d).sqrt * n.log2 / 5 ≤ lpChecks n d := by
  let B := (2 * d).sqrt
  have hsq : (B : ℝ) * B ≤ 2 * d := by
    exact_mod_cast (show B * B ≤ 2 * d from Nat.sqrt_le _)
  have hb : 2 * (B : ℝ) / 5 ≤ Real.sqrt ((d : ℝ) / 3) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  apply Nat.le_floor
  apply le_trans Nat.cast_div_le
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_div_right_comm]
  exact mul_le_mul hb (Real.log2_le_logb n) (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- Even including an additional test at zero shift, the count at the
same degree is at most two thirds of the reference. -/
theorem period_checks_with_zero_le_two_thirds {n d : ℕ} (h32 : 32 ≤ aksBits n)
    (hd : (aksBits n - 1) ^ 2 < 3 * d) :
    3 * (periodChecks (aksBits n) d + 1) ≤ 2 * lpChecks n d := by
  have hb := period_side h32 hd
  have hm := Nat.mul_le_mul_left (2 * d).sqrt (show 31 ≤ n.log2 by unfold aksBits at h32; omega)
  have href := lower_reference (n := n) (d := d)
  rw [Nat.mul_assoc] at href
  rw [periodChecks, aksBits, Nat.add_mul, Nat.one_mul, Nat.mul_comm n.log2]
  omega

/-- The count at the same degree is at most two thirds of the reference. -/
theorem period_checks_le_two_thirds {n d : ℕ} (h32 : 32 ≤ aksBits n)
    (hd : (aksBits n - 1) ^ 2 < 3 * d) :
    3 * periodChecks (aksBits n) d ≤ 2 * lpChecks n d :=
  (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (period_checks_with_zero_le_two_thirds h32 hd)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.period_budget
#print axioms CompactDualSpectrum.period_checks_with_zero_le_two_thirds
#print axioms CompactDualSpectrum.period_checks_le_two_thirds
