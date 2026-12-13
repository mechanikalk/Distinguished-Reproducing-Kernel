import PrimeTraceSeedBudget

/-!
# Telescoping budget for one recursive child

For n−1 = m q, reserve the fifth power of the bit length of q for
recursion. The remaining budget pays for the local trial charge and
either the seed sweep or the two traces per large-factor probe.
This is an inequality for the stated charges, independent of whether
a particular search returns a certificate.
-/

namespace CompactDualSpectrum

/-- Two traces per probe at indices bounded by n. -/
theorem trace_large_probe_budget {n m probes : ℕ} (hc : probes ≤ 4096 * (2 * aksBits m) ^ 2) :
    2 * probes * (2 * n.log2 + 1) * aksBits n ^ 2 ≤
      65536 * aksBits m ^ 2 * aksBits n ^ 3 := by
  have hw : 2 * n.log2 + 1 ≤ 2 * aksBits n := by unfold aksBits; omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hw)).trans ?_
  exact le_of_eq (by ring)

/-- Local trial charge plus the charge for the selected branch. -/
def traceNodeBudget (n m q : ℕ) : ℕ :=
  2 * aksBits n ^ 4 +
    if n.sqrt < q then 65536 * aksBits m ^ 2 * aksBits n ^ 3
    else 8198 * aksBits n ^ 5

private theorem log2_pair_le {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ n) : a.log2 + b.log2 ≤ n.log2 := by
  apply (Nat.le_log2 hn.ne').mpr
  rw [pow_add]
  exact (Nat.mul_le_mul (Nat.log2_self_le ha.ne') (Nat.log2_self_le hb.ne')).trans hab

private theorem fifth_power_drop {L Q : ℕ} (hq : Q ≤ L) :
    (L - Q) * L ^ 4 + Q ^ 5 ≤ L ^ 5 := by
  calc
    _ ≤ (L - Q) * L ^ 4 + Q * L ^ 4 := by
      rw [pow_succ' Q 4]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 4)) _
    _ = L ^ 5 := by rw [← add_mul, Nat.sub_add_cancel hq, pow_succ' L 4]

/-- The local charge and the reserve for the single child fit together
in the parent's fifth-power budget. -/
theorem traceNodeBudget_le {n m q : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m) (hq : 1 ≤ q)
    (he : m * q = n - 1) :
    traceNodeBudget n m q + 200000 * aksBits q ^ 5 ≤ 200000 * aksBits n ^ 5 := by
  have hs := log2_pair_le (by omega : 0 < n) (by omega : 0 < m) hq
    (he.le.trans (Nat.sub_le _ _))
  have hml : 1 ≤ m.log2 := (Nat.le_log2 (by omega : m ≠ 0)).mpr hm
  let L := aksBits n
  let Q := aksBits q
  let M := aksBits m
  let D := L - Q
  have hqL : Q < L := by unfold Q L aksBits; omega
  have hd : 1 ≤ D := by unfold D; omega
  have hmL : M ≤ L := by unfold M L aksBits; omega
  have hmd : M ≤ 2 * D := by unfold M D L Q aksBits; omega
  have htrial : L ^ 4 ≤ D * L ^ 4 := Nat.le_mul_of_pos_left _ hd
  have hdrop : D * L ^ 4 + Q ^ 5 ≤ L ^ 5 := fifth_power_drop hqL.le
  unfold traceNodeBudget
  split
  · have hlarge : M ^ 2 * L ^ 3 ≤ 2 * (D * L ^ 4) := by
      rw [sq]
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hmd hmL)).trans ?_
      exact le_of_eq (by ring)
    change 2 * L ^ 4 + 65536 * M ^ 2 * L ^ 3 + 200000 * Q ^ 5 ≤ 200000 * L ^ 5
    linarith only [hlarge, htrial, hdrop, Nat.zero_le (D * L ^ 4)]
  · next hsmall =>
    have hqq := log2_pair_le (by omega : 0 < n) hq hq (Nat.le_sqrt.mp (le_of_not_gt hsmall))
    have hld : L ≤ 3 * D := by unfold D L Q aksBits; omega
    have hsweep : L ^ 5 ≤ 3 * (D * L ^ 4) := by
      rw [pow_succ' L 4, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hld
    change 2 * L ^ 4 + 8198 * L ^ 5 + 200000 * Q ^ 5 ≤ 200000 * L ^ 5
    linarith only [hsweep, htrial, hdrop, Nat.zero_le (D * L ^ 4)]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_large_probe_budget
#print axioms CompactDualSpectrum.traceNodeBudget_le
