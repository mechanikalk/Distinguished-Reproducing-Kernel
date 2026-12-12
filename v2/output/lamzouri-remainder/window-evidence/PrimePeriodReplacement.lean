import PrimePeriodCriterion
import PrimePeriodScan

/-!
# A verified replacement for Step 6 of Lenstra–Pomerance Algorithm 3.3

Both scans run the same Boolean test in the same supplied algebra. The
counter records actual tests, including the first failed one. The valid
input and setup conditions are shared. Neither scan constructs a period
system. See PrimeGaussianDecision for a total single-pair implementation.
-/

namespace CompactDualSpectrum.PeriodData

variable {A : Type} [CommRing A] {n d : ℕ}

/-- Binary powering for the two versions of Step 6. -/
def binaryPower (x : A) (m : ℕ) : A :=
  if m = 0 then 1 else
    let y := binaryPower x (m / 2)
    if m % 2 = 0 then y * y else y * y * x
termination_by m
decreasing_by omega

theorem binaryPower_eq (x : A) (m : ℕ) : binaryPower x m = x ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [binaryPower]
    split
    · next h => rw [h, pow_zero]
    rw [ih _ (by omega)]
    dsimp only
    split
    · rw [← pow_add, show m / 2 + m / 2 = m by omega]
    · rw [← pow_add, ← pow_succ, show m / 2 + m / 2 + 1 = m by omega]

variable [Fintype A] (D : PeriodData A n d) [DecidableEq A]

def checkShift (a : ℕ) : Bool :=
  decide (binaryPower (D.α + a) n = D.σ D.α + a)

def referenceScan (b : ℕ) := shiftScan D.checkShift 1 b

def reducedScan := D.referenceScan (periodChecks (aksBits n) d - 1)

theorem referenceScan_iff (b : ℕ) : (D.referenceScan b).1 = true ↔
    ∀ a : ℕ, 1 ≤ a → a < 1 + b → D.shift a := by
  simp only [referenceScan, shiftScan_iff, checkShift, decide_eq_true_eq, binaryPower_eq, shift]

/-- Early exits in a shorter prefix never cost more shift tests. -/
theorem scan_count_le {b : ℕ} (hb : periodChecks (aksBits n) d - 1 ≤ b) :
    D.reducedScan.2 ≤ (D.referenceScan b).2 :=
  shiftScan_mono D.checkShift 1 hb

variable [CharP A n]

theorem reducedScan_iff (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hd : (aksBits n - 1) ^ 2 < 3 * d)
    (hfree : aksPowerFree n = true) (hsmall : ∀ x : ℕ, 2 ≤ x → x ≤ d → ¬ x ∣ n) :
    D.reducedScan.1 = true ↔ n.Prime := by
  rw [reducedScan, D.referenceScan_iff,
    show 1 + (periodChecks (aksBits n) d - 1) = periodChecks (aksBits n) d by
      unfold periodChecks; omega]
  exact (D.prime_iff_short_batch hn h32 hd hfree hsmall).symm

theorem referenceScan_prime (hp : n.Prime) (b : ℕ) :
    (D.referenceScan b).1 = true :=
  (D.referenceScan_iff b).mpr (fun a _ _ => D.shift_prime hp a)

/-- Same decision and a comparison of the actual counted calls. For
composites reaching this step, the first failing test is in the prefix.
For primes both scans finish and the shorter one uses at most two thirds
of the original calls. The lower bound on the target degree and the upper
rounding inequality are the relevant parts of Algorithm 3.3 Steps 3–4. -/
theorem replacement {target b : ℕ} (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hD : Real.log n ^ 2 / (3 * Real.log 2 ^ 2) < target) (hd : target ≤ d)
    (hb : Real.sqrt ((d : ℝ) / 3) * Real.log n / Real.log 2 < (b : ℝ) + 1)
    (hfree : aksPowerFree n = true) (hsmall : ∀ x : ℕ, 2 ≤ x → x ≤ d → ¬ x ∣ n) :
    (D.reducedScan.1 = true ↔ n.Prime) ∧
    D.reducedScan.1 = (D.referenceScan b).1 ∧
    D.reducedScan.2 ≤ (D.referenceScan b).2 ∧
    (n.Prime → 3 * D.reducedScan.2 ≤ 2 * (D.referenceScan b).2 ∧
      D.reducedScan.2 < (D.referenceScan b).2) := by
  have hc := lp_algorithm_comparison hn h32 hD hd hb
  have hle : periodChecks (aksBits n) d - 1 ≤ b := by omega
  have he := D.reducedScan_iff hn h32 (lp_degree_bound hn hD hd) hfree hsmall
  refine ⟨he, ?_, D.scan_count_le hle, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    refine ⟨fun h => D.referenceScan_prime (he.mp h) b, fun h => ?_⟩
    rw [reducedScan, D.referenceScan_iff]
    exact fun a ha hb' => (D.referenceScan_iff b).mp h a ha (by omega)
  · intro hp
    have hx : D.reducedScan.2 = periodChecks (aksBits n) d - 1 :=
      shiftScan_success D.checkShift 1 _ (he.mpr hp)
    have hy : (D.referenceScan b).2 = b :=
      shiftScan_success D.checkShift 1 _ (D.referenceScan_prime hp b)
    omega

end CompactDualSpectrum.PeriodData

#print axioms CompactDualSpectrum.PeriodData.binaryPower_eq
#print axioms CompactDualSpectrum.PeriodData.reducedScan_iff
#print axioms CompactDualSpectrum.PeriodData.replacement
