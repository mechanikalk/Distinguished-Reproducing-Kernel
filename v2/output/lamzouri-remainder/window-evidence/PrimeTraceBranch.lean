import PrimeTraceJointCheck
import PrimeTraceSmooth

/-!
# A bounded search on both reciprocal groups

An index e = r t projects the trace to its t-th harmonic. The tests need
only the prime factors of r. No factorization of t enters the test.
The two fixed P-256 coordinates are used as integers for all moduli.
-/

namespace CompactDualSpectrum

open GridComparison

/-- The two projected traces for a proposed factored part r of e. -/
def traceProjection (n e r : ℕ) : ℕ × ℕ :=
  ((traceFast (bR.toNat : ZMod n) (e/r)).val,
   (traceFast (xR : ZMod n) (e/r)).val)

/-- First try each seed alone, then permit complementary witnesses. -/
def traceIndicesCheck (n e : ℕ) (qs : List ℕ) : Bool :=
  let r := qs.prod
  let xy := traceProjection n e r
  decide (n.sqrt + 1 < r) && (traceOrderCheck n xy.1 r qs ||
    traceOrderCheck n xy.2 r qs || traceJointCheck n xy.1 xy.2 r qs)

theorem traceIndicesCheck_prime {n e : ℕ} {qs : List ℕ} (hn : 1 < n)
    (hq : ∀ q ∈ qs, Nat.Prime q) (h : traceIndicesCheck n e qs = true) : n.Prime := by
  simp only [traceIndicesCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hr, (ha | hb) | hc⟩
  · exact traceOrderCheck_prime hn hr hq ha
  · exact traceOrderCheck_prime hn hr hq hb
  · exact traceJointCheck_prime hn hr hq hc

/-- A failed attempt carries no compositeness claim. -/
def traceQuick (n : ℕ) : Bool :=
  decide (1 < n) && (traceIndicesCheck n (n-1) (traceSmallFactors n) ||
    traceIndicesCheck n (n+1) (traceSmallFactors (n+2)))

theorem traceQuick_prime {n : ℕ} (h : traceQuick n = true) : n.Prime := by
  simp only [traceQuick, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn, ha | hb⟩
  · exact traceIndicesCheck_prime hn (traceSmallFactors_spec hn).1 ha
  · exact traceIndicesCheck_prime hn (traceSmallFactors_spec (n := n+2) (by omega)).1 hb

theorem traceQuick_short {n : ℕ} (hm : (traceSmallFactors n).prod ≤ n.sqrt + 1)
    (hp : (traceSmallFactors (n+2)).prod ≤ n.sqrt + 1) : traceQuick n = false := by
  simp [traceQuick, traceIndicesCheck, not_lt_of_ge hm, not_lt_of_ge hp]

/-- On the first input the positive check uses n-1. The second uses n+1. -/
theorem traceQuick_examples :
    traceIndicesCheck 1213 1212 (traceSmallFactors 1213) = true ∧
    traceIndicesCheck 1619 1620 (traceSmallFactors 1621) = true ∧
    traceQuick 1213 = true ∧ traceQuick 1619 = true := by
  decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceIndicesCheck_prime
#print axioms CompactDualSpectrum.traceQuick_prime
#print axioms CompactDualSpectrum.traceQuick_short
#print axioms CompactDualSpectrum.traceQuick_examples
