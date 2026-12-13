import PrimeTraceCascadeBudget

/-!
# Fifth-power budget for a recursion with up to two children

A single child can be close to the parent in bit length. The cofactor
then limits the local search cost. With two children at most the square
root, each child has at most two thirds of the parent's bit length,
including rounding at the smallest inputs.
-/

namespace CompactDualSpectrum

private theorem traceTree_four_le_five (n : ℕ) : aksBits n ^ 4 ≤ aksBits n ^ 5 :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)

theorem traceTree_base (n : ℕ) :
    8 * aksBits n ^ 4 + 8198 * aksBits n ^ 5 ≤ 800000 * aksBits n ^ 5 := by
  have := traceTree_four_le_five n
  omega

/-- Scale the single-child reserve by four to pay the larger local charge. -/
theorem traceTree_one {n m q : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m) (hq : 1 ≤ q)
    (he : m * q = n - 1) :
    8 * aksBits n ^ 4 +
      (if n.sqrt < q then 65536 * aksBits m ^ 2 * aksBits n ^ 3 else 8198 * aksBits n ^ 5) +
      800000 * aksBits q ^ 5 ≤ 800000 * aksBits n ^ 5 := by
  have h := traceNodeBudget_le hn hm hq he
  unfold traceNodeBudget at h
  omega

private theorem traceTree_child {n u : ℕ} (hn : 5 ≤ n) (hu : u ≤ n.sqrt) :
    243 * aksBits u ^ 5 ≤ 32 * aksBits n ^ 5 := by
  have hL : 2 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
  have hlog : u.log2 + u.log2 ≤ n.log2 := by
    by_cases h0 : u = 0
    · subst u
      exact Nat.zero_le _
    apply (Nat.le_log2 (by omega : n ≠ 0)).mpr
    rw [pow_add]
    exact (Nat.mul_le_mul (Nat.log2_self_le h0) (Nat.log2_self_le h0)).trans
      (Nat.le_sqrt.mp hu)
  have hbits : 3 * aksBits u ≤ 2 * aksBits n := by unfold aksBits; omega
  have hh := Nat.pow_le_pow_left hbits 5
  rw [mul_pow, mul_pow] at hh
  exact hh

/-- The two children together use at most 64/243 of the reserve. -/
theorem traceTree_two {n u v : ℕ} (hn : 5 ≤ n) (hu : u ≤ n.sqrt) (hv : v ≤ n.sqrt) :
    8 * aksBits n ^ 4 + 8198 * aksBits n ^ 5 + 800000 * aksBits u ^ 5 +
      800000 * aksBits v ^ 5 ≤ 800000 * aksBits n ^ 5 := by
  have h1 := traceTree_child hn hu
  have h2 := traceTree_child hn hv
  have h3 := traceTree_four_le_five n
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceTree_base
#print axioms CompactDualSpectrum.traceTree_one
#print axioms CompactDualSpectrum.traceTree_two
