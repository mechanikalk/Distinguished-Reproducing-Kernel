import PrimePeriodReplacement

/-!
# Cost comparison for the actual executed prefix

Charge the same setup cost to both procedures and let each attempted
positive shift have its own cost. Once the shorter prefix fails, the longer
one stops at the very same shift. When the candidate is prime, both scans
finish and the shorter one avoids a nonempty suffix.
-/

namespace CompactDualSpectrum

theorem shiftScan_same_failure (check : ℕ → Bool) (start : ℕ) {m l : ℕ} (hle : m ≤ l)
    (h : (shiftScan check start m).1 = false) :
    shiftScan check start m = shiftScan check start l := by
  induction m generalizing start l with
  | zero => simp [shiftScan] at h
  | succ m ih =>
    cases l with
    | zero => omega
    | succ l =>
      conv_lhs => rw [shiftScan]
      conv_rhs => rw [shiftScan]
      by_cases hc : check start = true
      · rw [if_pos hc, if_pos hc]
        rw [shiftScan, if_pos hc] at h
        rw [ih (start + 1) (Nat.le_of_succ_le_succ hle) h]
      · rw [if_neg hc, if_neg hc]

/-- Cost of the common setup and all attempted shifts. Index 0 charges
the first positive shift. Each procedure has the same cost at the same index. -/
def periodWork (setup : ℕ) (cost : ℕ → ℕ) (result : Bool × ℕ) :=
  setup + ∑ i ∈ Finset.range result.2, cost i

namespace PeriodData

variable {A : Type} [CommRing A] [Fintype A] {n d : ℕ} (D : PeriodData A n d)
  [DecidableEq A] [CharP A n]

/-- Compare Step 6 on every pseudofield satisfying the common setup.
Early composite exits have the same exact count. Successful prime inputs
save work even when different shifts have different positive prices. -/
theorem work_comparison {target b : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hD : Real.log n ^ 2 / (3 * Real.log 2 ^ 2) < target) (hd : target ≤ d)
    (hb : Real.sqrt ((d : ℝ) / 3) * Real.log n / Real.log 2 < (b : ℝ) + 1)
    (hfree : aksPowerFree n = true) (hsmall : ∀ x : ℕ, 2 ≤ x → x ≤ d → ¬ x ∣ n)
    (setup : ℕ) (cost : ℕ → ℕ) (hcost : ∀ i, 0 < cost i) :
    (D.reducedScan.1 = true ↔ n.Prime) ∧
    (¬n.Prime → D.reducedScan = D.referenceScan b) ∧
    (n.Prime → periodWork setup cost D.reducedScan <
      periodWork setup cost (D.referenceScan b)) := by
  obtain ⟨he, _, _, hc⟩ := D.replacement hn h32 hD hd hb hfree hsmall
  refine ⟨he, ?_, ?_⟩
  · intro hcomp
    have hbnd := lp_algorithm_comparison hn h32 hD hd hb
    have hfail : D.reducedScan.1 = false := Bool.eq_false_iff.mpr (fun ht => hcomp (he.mp ht))
    exact shiftScan_same_failure D.checkShift 1
      (show periodChecks (aksBits n) d - 1 ≤ b by omega) hfail
  · intro hp
    have hlt := (hc hp).2
    apply Nat.add_lt_add_left
    have hi := Finset.sum_le_sum_of_subset (f := cost) (Finset.range_mono hlt)
    rw [Finset.sum_range_succ] at hi
    exact (Nat.lt_add_of_pos_right (hcost _)).trans_le hi

end PeriodData
end CompactDualSpectrum

#print axioms CompactDualSpectrum.shiftScan_same_failure
#print axioms CompactDualSpectrum.PeriodData.work_comparison
