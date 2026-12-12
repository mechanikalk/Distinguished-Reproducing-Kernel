import PrimeCyclicCompute
import PrimePublishedCount

/-!
# Arithmetic cost at the same cyclic modulus

Each dense cyclic convolution forms r coefficients with r products each.
We count coefficient multiplications for full batches and charge one extra
unit per trial divisor in the reduced algorithm. This model excludes early
termination, modulus selection and the bit cost of individual operations.
-/

namespace CompactDualSpectrum

/-- Coefficient multiplications in shifts 1 through m, with no early exit. -/
def batchCost (n r m : ℕ) [NeZero r] : ℕ :=
  ∑ i ∈ Finset.range m, aksConvolutions n r (i + 1) * r ^ 2

/-- Every shift at fixed n and r has the same cost in this model. -/
theorem batchCost_eq (n r m : ℕ) [NeZero r] :
    batchCost n r m = m * (aksConvolutions n r 1 * r ^ 2) := by
  calc
    _ = ∑ _i ∈ Finset.range m, aksConvolutions n r 1 * r ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [aksConvolutions_eq n r (i + 1) 1]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The reduced shift count is strictly smaller than its cyclic modulus. -/
theorem reduced_count_lt_modulus {L r : ℕ} (hr : 1 < r) (hL : 7 ≤ L)
    (hU : (L - 1) ^ 2 ≤ r.totient) :
    (L * r.totient.sqrt + 2) / 4 + 1 < r := by
  apply lt_of_le_of_lt _ (Nat.totient_lt r hr)
  let U := r.totient.sqrt
  have h₁ : L - 1 ≤ U := Nat.le_sqrt'.mpr hU
  have h₂ : U * U ≤ r.totient := Nat.sqrt_le _
  have h₃ := Nat.mul_le_mul_right U (show L ≤ U + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h₃
  have h₄ := Nat.mul_le_mul_right U (show 6 ≤ U by omega)
  change (L * U + 2) / 4 + 1 ≤ r.totient
  omega

/-- Even charging s² additional trial divisions, the reduced batch costs
strictly less than half the published Step 5 batch at the same n and r. -/
theorem twice_reduced_cost_lt_published {n r : ℕ} [NeZero r] (hr : 1 < r)
    (hL : 7 ≤ aksBits n) (hU : (aksBits n - 1) ^ 2 ≤ r.totient) :
    2 * (batchCost n r ((aksBits n * r.totient.sqrt + 2) / 4 + 1) +
      ((aksBits n * r.totient.sqrt + 2) / 4 + 1) ^ 2) <
        batchCost n r (publishedChecks n r) := by
  let s := (aksBits n * r.totient.sqrt + 2) / 4 + 1
  have hs : 0 < s := Nat.succ_pos _
  have hsr : s < r := reduced_count_lt_modulus hr hL hU
  have hn : 1 < n := by
    by_contra hn
    rw [aksBits, Nat.log2_def, if_neg (by omega : ¬ 2 ≤ n)] at hL
    omega
  let c := aksConvolutions n r 1 * r ^ 2
  have hc : 2 * s < c := by
    calc
      2 * s < 2 * r := Nat.mul_lt_mul_of_pos_left hsr (by decide)
      _ ≤ r * r := Nat.mul_le_mul_right _ hr
      _ = r ^ 2 := (sq r).symm
      _ ≤ c := Nat.le_mul_of_pos_left _ (aksConvolutions_pos hn r 1)
  have htrial : 2 * s ^ 2 < s * c := by
    rw [sq, mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hc hs
  have hpub : 3 * (s * c) ≤ publishedChecks n r * c := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right c (three_mul_reduced_le_published hL hU)
  rw [batchCost_eq, batchCost_eq]
  change 2 * (s * c + s ^ 2) < publishedChecks n r * c
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.aksConvolutions_eq
#print axioms CompactDualSpectrum.aksConvolutions_pos
#print axioms CompactDualSpectrum.batchCost_eq
#print axioms CompactDualSpectrum.twice_reduced_cost_lt_published
