import PrimeTraceSmooth

/-!
# Work for a two-seed attempt at the two neighbouring indices

The schedule covers both projections, both individual order checks and
the joint check at each of n−1 and n+1, even if a test exits early.
It counts trace-ladder products and the fuel of the two trial searches.
The final schoolbook charge applies to these operations only. It excludes
gcd work, other bookkeeping and any subsequent search.
-/

namespace CompactDualSpectrum

/-- For r the product of the extracted factors, project both seeds by
e/r. Charge four full returns and two half-index tests, then four
quotient tests per list entry, including repeated factors. -/
def traceIndicesProducts (n e : ℕ) (qs : List ℕ) : ℕ :=
  let r := qs.prod
  let count k := traceFastProducts (0 : ZMod n) k
  2 * count (e / r) + 4 * count r + 2 * count (r / 2) +
    4 * (qs.map fun q ↦ count (r / q)).sum

/-- The ladder performs the same number of ring products at any seed. -/
theorem traceProducts_seed_independent (n k : ℕ) (x : ZMod n) :
    traceFastProducts x k = traceFastProducts (0 : ZMod n) k := by
  rw [traceFastProducts_eq, traceFastProducts_eq]

/-- One side costs at most (8 + 4L)(2L−1) products for L input bits.
Writing L as m+1 gives the stated bound using m ≤ m². -/
theorem traceIndicesProducts_le {n e : ℕ} {qs : List ℕ}
    (he : e ≤ n + 2) (hr : qs.prod ≤ n + 2) (hlen : qs.length ≤ aksBits (n + 2)) :
    traceIndicesProducts n e qs ≤ 12 * aksBits (n + 2) ^ 2 := by
  let m := (n + 2).log2
  let c := 2 * m + 1
  let count k := traceFastProducts (0 : ZMod n) k
  have hc (k : ℕ) (hk : k ≤ n + 2) : count k ≤ c := by
    unfold count
    rw [traceFastProducts_eq]
    split
    · exact Nat.zero_le _
    · next hk0 =>
      have hlog : k.log2 ≤ m := (Nat.le_log2 (by omega : n + 2 ≠ 0)).mpr
        ((Nat.log2_self_le hk0).trans hk)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlog) 1
  let costs := qs.map fun q ↦ count (qs.prod / q)
  have hcost (a) (ha : a ∈ costs) : a ≤ c := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact hc _ ((Nat.div_le_self _ _).trans hr)
  have hs : costs.sum ≤ (m + 1) * c := by
    have h := List.sum_le_card_nsmul costs c hcost
    simp only [costs, List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hlen)
  have hproj := hc _ ((Nat.div_le_self e qs.prod).trans he)
  have hfull := hc _ hr
  have hhalf := hc _ ((Nat.div_le_self qs.prod 2).trans hr)
  calc
    _ ≤ 2 * c + 4 * c + 2 * c + 4 * ((m + 1) * c) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ hproj) (Nat.mul_le_mul_left _ hfull))
        (Nat.mul_le_mul_left _ hhalf)) (Nat.mul_le_mul_left _ hs)
    _ ≤ 12 * (m + 1) ^ 2 := by
      unfold c
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]

/-- Full product schedule for the two neighbouring indices. -/
def traceBranchProducts (n : ℕ) : ℕ :=
  traceIndicesProducts n (n - 1) (traceSmallFactors n) +
  traceIndicesProducts n (n + 1) (traceSmallFactors (n + 2))

/-- Search fuel used as a cap on the number of trial divisions. -/
def traceBranchTrials (n : ℕ) : ℕ :=
  let L := aksBits n
  let L' := aksBits (n + 2)
  (L ^ 2 + L) + (L' ^ 2 + L')

private theorem bits_le_plus_two {a n : ℕ} (ha : a ≤ n + 2) :
    aksBits a ≤ aksBits (n + 2) := by
  apply Nat.succ_le_succ
  by_cases h : a = 0
  · subst a
    exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega : n + 2 ≠ 0)).mpr ((Nat.log2_self_le h).trans ha)

theorem traceBranchProducts_le (n : ℕ) :
    traceBranchProducts n ≤ 24 * aksBits (n + 2) ^ 2 := by
  have side (a : ℕ) (ha : a ≤ n + 2) :
      traceIndicesProducts n (a - 1) (traceSmallFactors a) ≤ 12 * aksBits (n + 2) ^ 2 := by
    have he := (Nat.sub_le a 1).trans ha
    by_cases h : 1 < a
    · obtain ⟨_, hd, hs⟩ := traceSmallFactors_spec h
      exact traceIndicesProducts_le he ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans he)
        (hs.trans (bits_le_plus_two ha))
    · have hnil : traceSmallFactors a = [] := by
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> decide
      rw [hnil]
      exact traceIndicesProducts_le he (by rw [List.prod_nil]; omega) (Nat.zero_le _)
  have h := Nat.add_le_add (side n (by omega)) (side (n + 2) le_rfl)
  rw [show n + 2 - 1 = n + 1 by omega, ← add_mul] at h
  exact h

theorem traceBranchTrials_le (n : ℕ) :
    traceBranchTrials n ≤ 3 * aksBits (n + 2) ^ 2 := by
  have h := bits_le_plus_two (show n ≤ n + 2 by omega)
  have h2 : 2 ≤ aksBits (n + 2) :=
    Nat.succ_le_succ ((Nat.le_log2 (by omega : n + 2 ≠ 0)).mpr (by omega))
  have hsq := Nat.pow_le_pow_left h 2
  have hlin := Nat.mul_le_mul_right (aksBits (n + 2)) h2
  rw [← sq] at hlin
  unfold traceBranchTrials
  dsimp only
  omega

/-- Combined count before applying the schoolbook weight. -/
theorem traceBranchOperations_le (n : ℕ) :
    traceBranchProducts n + traceBranchTrials n ≤ 27 * aksBits (n + 2) ^ 2 := by
  have h := Nat.add_le_add (traceBranchProducts_le n) (traceBranchTrials_le n)
  rw [← add_mul] at h
  exact h

/-- One L² charge for each ring product or trial step, with L the bit
length of n+2. This is a work model for the indicated operations. -/
def traceBranchWork (n : ℕ) : ℕ :=
  (traceBranchProducts n + traceBranchTrials n) * aksBits (n + 2) ^ 2

theorem traceBranchWork_le (n : ℕ) :
    traceBranchWork n ≤ 27 * aksBits (n + 2) ^ 4 := by
  refine (Nat.mul_le_mul_right _ (traceBranchOperations_le n)).trans ?_
  exact le_of_eq (by ring)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceProducts_seed_independent
#print axioms CompactDualSpectrum.traceIndicesProducts_le
#print axioms CompactDualSpectrum.traceBranchProducts_le
#print axioms CompactDualSpectrum.traceBranchTrials_le
#print axioms CompactDualSpectrum.traceBranchOperations_le
#print axioms CompactDualSpectrum.traceBranchWork_le
