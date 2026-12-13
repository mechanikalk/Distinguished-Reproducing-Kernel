import PrimeTraceOrder
import PrimeHarmonicP256

/-!
# Exhaustive deterministic search for a full-order trace

Start with the two P-256 seeds reduced modulo the input, then try every
residue in increasing order. Repeated seeds are deliberately counted.
The factor list for n - 1 comes from the computable trial division in
Nat.primeFactorsList. Neither factoring nor the exhaustive scan carries
a polynomial bound in the input bit length here.

The counter records calls to traceOrderCheck. It excludes the work of
factoring and the internal operations of each check.
-/

namespace CompactDualSpectrum

open GridComparison

/-- Two preferred seeds followed by the ordinary residue enumeration. -/
def traceSeedAt (n : ℕ) : ℕ → ℕ
  | 0 => bR.toNat % n
  | 1 => xR % n
  | i + 2 => i

theorem traceSeedAt_lt {n i : ℕ} (hn : 0 < n) (hi : i < n + 2) : traceSeedAt n i < n := by
  rcases i with _ | _ | i
  · exact Nat.mod_lt _ hn
  · exact Nat.mod_lt _ hn
  · rw [traceSeedAt]
    omega

/-- Tail recursion avoids allocating a list of all residues. The index
also counts how many seeds have already been tried. -/
private def traceScan (n : ℕ) (qs : List ℕ) : ℕ → ℕ → Option ℕ × ℕ
  | 0, i => (none, i)
  | fuel + 1, i =>
    let x := traceSeedAt n i
    if traceOrderCheck n x (n - 1) qs then (some x, i + 1)
    else traceScan n qs fuel (i + 1)

/-- The first successful seed and its inclusive count, or a failed scan
and its full count. The factors are computed once and shared by all calls. -/
def traceSearch (n : ℕ) : Option ℕ × ℕ :=
  traceScan n (n - 1).primeFactorsList (n + 2) 0

def traceFirst (n : ℕ) : Option ℕ := (traceSearch n).1

def traceFirstChecks (n : ℕ) : ℕ := (traceSearch n).2

private theorem traceScan_spec (n : ℕ) (qs : List ℕ) (fuel i : ℕ) :
    (∃ j, i ≤ j ∧ j < i + fuel ∧
      traceScan n qs fuel i = (some (traceSeedAt n j), j + 1) ∧
      traceOrderCheck n (traceSeedAt n j) (n - 1) qs = true ∧
      ∀ a, i ≤ a → a < j → traceOrderCheck n (traceSeedAt n a) (n - 1) qs = false) ∨
    (traceScan n qs fuel i = (none, i + fuel) ∧
      ∀ a, i ≤ a → a < i + fuel → traceOrderCheck n (traceSeedAt n a) (n - 1) qs = false) := by
  induction fuel generalizing i with
  | zero => exact Or.inr ⟨rfl, fun _ _ _ => by omega⟩
  | succ fuel ih =>
    rw [traceScan]
    split
    · next ht => exact Or.inl ⟨i, le_rfl, by omega, rfl, ht, fun _ _ _ => by omega⟩
    · next ht =>
      have hf := Bool.eq_false_iff.mpr ht
      rcases ih (i + 1) with ⟨j, hi, hj, he, hs, hprev⟩ | ⟨he, hprev⟩
      · refine Or.inl ⟨j, by omega, by omega, he, hs, ?_⟩
        intro a ha haj
        rcases ha.eq_or_lt with rfl | h
        · exact hf
        · exact hprev a h haj
      · refine Or.inr ⟨by rw [he, show i + 1 + fuel = i + (fuel + 1) by omega], ?_⟩
        intro a ha haj
        rcases ha.eq_or_lt with rfl | h
        · exact hf
        · exact hprev a h (by omega)

/-- The first successful index is minimal. Failure means every call
returned false and the complete budget was spent. -/
theorem traceSearch_spec (n : ℕ) :
    (∃ j, j < n + 2 ∧ traceSearch n = (some (traceSeedAt n j), j + 1) ∧
      traceOrderCheck n (traceSeedAt n j) (n - 1) (n - 1).primeFactorsList = true ∧
      ∀ a < j, traceOrderCheck n (traceSeedAt n a) (n - 1) (n - 1).primeFactorsList = false) ∨
    (traceSearch n = (none, n + 2) ∧ ∀ a < n + 2,
      traceOrderCheck n (traceSeedAt n a) (n - 1) (n - 1).primeFactorsList = false) := by
  simpa only [traceSearch, Nat.zero_le, true_and, true_implies, zero_add] using
    traceScan_spec n (n - 1).primeFactorsList (n + 2) 0

theorem traceFirstChecks_le (n : ℕ) : traceFirstChecks n ≤ n + 2 := by
  unfold traceFirstChecks
  rcases traceSearch_spec n with ⟨j, hj, he, _⟩ | ⟨he, _⟩
  · rw [he]
    exact hj
  · rw [he]

theorem traceFirst_prime {n : ℕ} (hp : n.Prime) :
    ∃ x : ℕ, traceFirst n = some x ∧ x < n ∧
      traceOrderCheck n x (n - 1) (n - 1).primeFactorsList = true := by
  rcases traceSearch_spec n with ⟨j, hj, he, ht, _⟩ | ⟨_, hfail⟩
  · exact ⟨traceSeedAt n j, by rw [traceFirst, he], traceSeedAt_lt hp.pos hj, ht⟩
  · obtain ⟨x, hx, ht⟩ := traceOrderCheck_exists hp
    have hf := hfail (x + 2) (by omega)
    rw [traceSeedAt, ht] at hf
    contradiction

/-- Every composite at least five exhausts the scan, including both
preferred seeds even if they coincide with each other. -/
theorem traceFirst_composite {n : ℕ} (hn : 5 ≤ n) (hc : ¬ n.Prime) :
    traceFirst n = none ∧ traceFirstChecks n = n + 2 := by
  rcases traceSearch_spec n with ⟨_, _, _, ht, _⟩ | ⟨he, _⟩
  · exact (hc (traceOrderCheck_prime (by omega) (traceOrder_size hn)
      (fun _ h => Nat.prime_of_mem_primeFactorsList h) ht)).elim
  · simp only [traceFirst, traceFirstChecks, he, and_self]

/-- Only 2 and 3 are accepted directly. At five and above acceptance
requires the full-order trace check. -/
def tracePrime (n : ℕ) : Bool :=
  if n < 5 then n == 2 || n == 3 else (traceFirst n).isSome

theorem tracePrime_iff (n : ℕ) : tracePrime n = true ↔ n.Prime := by
  rw [tracePrime]
  split
  · interval_cases n <;> decide
  · by_cases hp : n.Prime
    · obtain ⟨x, hx, _⟩ := traceFirst_prime hp
      simp [hx, hp]
    · simp [(traceFirst_composite (by omega) hp).1, hp]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceSeedAt_lt
#print axioms CompactDualSpectrum.traceSearch_spec
#print axioms CompactDualSpectrum.traceFirstChecks_le
#print axioms CompactDualSpectrum.traceFirst_prime
#print axioms CompactDualSpectrum.traceFirst_composite
#print axioms CompactDualSpectrum.tracePrime_iff
