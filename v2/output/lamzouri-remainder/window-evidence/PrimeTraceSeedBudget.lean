import PrimeTraceLadder

/-!
# Cost of the short-seed schedule

Write L for the input bit length. Count one trace per candidate check
and allow up to 3L traces per growth step. Charge L² per ring product.
The estimates below apply to schedules meeting the stated limits.
The separate gcd and candidate setup counts are unweighted.
-/

namespace CompactDualSpectrum

/-- Uniform product count, including index zero. -/
theorem traceFastProducts_le_of_le {R : Type*} [CommRing R] (x : R)
    {k n : ℕ} (hk : k ≤ n) : traceFastProducts x k ≤ 2 * n.log2 + 1 := by
  rw [traceFastProducts_eq]
  split
  · exact Nat.zero_le _
  · next hk0 =>
    have hlog : k.log2 ≤ n.log2 :=
      (Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.log2_self_le hk0).trans hk)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlog) 1

/-- One setup per candidate. -/
theorem trace_seed_setup_le {n checks : ℕ} (hc : checks ≤ 4096 * n.log2 ^ 2) :
    checks ≤ 4096 * aksBits n ^ 2 :=
  hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2))

/-- Allow one trace per candidate and three per bit per growth step. -/
theorem trace_seed_calls_le {n checks growth : ℕ}
    (hc : checks ≤ 4096 * n.log2 ^ 2) (hg : growth ≤ n.log2) :
    checks + 3 * aksBits n * growth ≤ 4099 * aksBits n ^ 2 := by
  have hg' : growth ≤ aksBits n := hg.trans (Nat.le_succ _)
  refine (Nat.add_le_add (trace_seed_setup_le hc) (Nat.mul_le_mul_left _ hg')).trans ?_
  exact le_of_eq (by ring)

/-- Allow one gcd per candidate and up to 1+2L per growth step. -/
theorem trace_seed_gcd_calls_le {n checks growth : ℕ}
    (hc : checks ≤ 4096 * n.log2 ^ 2) (hg : growth ≤ n.log2) :
    checks + (1 + 2 * aksBits n) * growth ≤ 4099 * aksBits n ^ 2 := by
  have h : 1 + 2 * aksBits n ≤ 3 * aksBits n := by unfold aksBits; omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right growth h) checks).trans
    (trace_seed_calls_le hc hg)

/-- Schoolbook charge for all trace products in this schedule. -/
theorem trace_seed_budget {n checks growth : ℕ}
    (hc : checks ≤ 4096 * n.log2 ^ 2) (hg : growth ≤ n.log2) :
    (checks + 3 * aksBits n * growth) * (2 * n.log2 + 1) * aksBits n ^ 2 ≤
      8198 * aksBits n ^ 5 := by
  have hw : 2 * n.log2 + 1 ≤ 2 * aksBits n := by unfold aksBits; omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (trace_seed_calls_le hc hg) hw)).trans ?_
  exact le_of_eq (by ring)

/-- Apply the budget to a concrete sequence of (seed, index) pairs.
Entries may repeat and the seeds can depend on the earlier responses. -/
theorem trace_seed_schedule_budget {R : Type*} [CommRing R] {n checks growth : ℕ}
    (hc : checks ≤ 4096 * n.log2 ^ 2) (hg : growth ≤ n.log2)
    (calls : List (R × ℕ)) (hcount : calls.length ≤ checks + 3 * aksBits n * growth)
    (hindex : ∀ c ∈ calls, c.2 ≤ n) :
    (calls.map fun c ↦ traceFastProducts c.1 c.2).sum * aksBits n ^ 2 ≤
      8198 * aksBits n ^ 5 := by
  let costs := calls.map fun c ↦ traceFastProducts c.1 c.2
  have hcost (a : ℕ) (ha : a ∈ costs) : a ≤ 2 * n.log2 + 1 := by
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp ha
    exact traceFastProducts_le_of_le c.1 (hindex c hmem)
  have hsum := List.sum_le_card_nsmul costs _ hcost
  simp only [costs, List.length_map, smul_eq_mul] at hsum
  exact (Nat.mul_le_mul_right _ (hsum.trans (Nat.mul_le_mul_right _ hcount))).trans
    (trace_seed_budget hc hg)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceFastProducts_le_of_le
#print axioms CompactDualSpectrum.trace_seed_setup_le
#print axioms CompactDualSpectrum.trace_seed_calls_le
#print axioms CompactDualSpectrum.trace_seed_gcd_calls_le
#print axioms CompactDualSpectrum.trace_seed_budget
#print axioms CompactDualSpectrum.trace_seed_schedule_budget
