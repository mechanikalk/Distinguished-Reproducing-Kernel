import PrimeTraceSearch
import PrimeTraceVerify

/-!
# Completeness and the cost of verifying supplied data

For every prime this code constructs a finite recursive harmonic proof.
The fifth-power estimate is for checking the data with indexed access.
Generating the data includes both factoring and a potentially exhaustive
seed scan. The distinction is witnessed by the composite scan theorem.
-/

namespace CompactDualSpectrum

def traceProofSeed (n : ℕ) : ℕ := (traceFirst n).getD 0

def traceProofFactors (n : ℕ) : List ℕ := (n-1).primeFactorsList

private theorem child_bits {n q : ℕ} (hp : n.Prime) (hn : 5 ≤ n)
    (hq : q ∈ traceProofFactors n) : q.log2 < n.log2 := by
  have hprime := Nat.prime_of_mem_primeFactorsList hq
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlt : q ≤ n / 2 := by
    by_cases h2 : q = 2
    · omega
    have hqodd := hprime.eq_two_or_odd.resolve_left h2
    have hdiv : q ∣ n - 1 := Nat.dvd_of_mem_primeFactorsList hq
    obtain ⟨d, hd⟩ := hdiv
    have hd2 : 2 ≤ d := by
      rcases d with _ | _ | d
      · rw [mul_zero] at hd; omega
      · simp only [Nat.zero_add, mul_one] at hd; omega
      · omega
    have := Nat.mul_le_mul_left q hd2
    omega
  rw [Nat.log2_def n, if_pos (by omega)]
  exact Nat.lt_succ_of_le ((Nat.le_log2 (by omega)).mpr
    ((Nat.log2_self_le hprime.ne_zero).trans hlt))

theorem traceVerify_complete {n fuel : ℕ} (hp : n.Prime) (hl : n.log2 ≤ fuel) :
    traceVerify traceProofSeed traceProofFactors fuel n = true := by
  induction fuel generalizing n with
  | zero =>
    have : 1 ≤ n.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
    omega
  | succ fuel ih =>
    by_cases hn : n < 5
    · rw [traceVerify_small hn]
      interval_cases n <;> first | decide | contradiction
    rw [traceVerify_succ_iff (by omega)]
    obtain ⟨x, hx, hs, hc⟩ := traceFirst_prime hp
    refine ⟨by simpa only [traceProofSeed, hx, Option.getD_some] using hs,
      by simpa only [traceProofSeed, hx, Option.getD_some] using hc, ?_⟩
    intro q hq
    have := child_bits hp (by omega) hq
    exact ih (Nat.prime_of_mem_primeFactorsList hq) (by omega)

/-- This executable version makes recursive calls for every claimed
prime factor. It uses no Gaussian or AKS branch. -/
def traceRecursivePrime (n : ℕ) : Bool :=
  traceVerify traceProofSeed traceProofFactors n.log2 n

theorem traceRecursivePrime_iff (n : ℕ) : traceRecursivePrime n = true ↔ n.Prime :=
  ⟨traceVerify_sound, fun h => traceVerify_complete h le_rfl⟩

/-- Every prime has a proof with this verification budget. The charge
does not include producing the witness functions or computing their values. -/
theorem trace_fifth_power_certificate (n : ℕ) :
    n.Prime ↔ ∃ seed : ℕ → ℕ, ∃ fs : ℕ → List ℕ,
      traceVerify seed fs n.log2 n = true ∧
      traceVerifyWork fs n.log2 n ≤ 2 * aksBits n ^ 5 ∧
      traceVerifyProductWork seed fs n.log2 n ≤ 6 * aksBits n ^ 5 := by
  constructor
  · intro hp
    have h := traceVerify_complete hp le_rfl
    refine ⟨_, _, h, ?_, ?_⟩
    · apply (traceVerifyWork_le h).trans
      rw [aksBits, pow_succ' _ 4, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    · apply (traceVerifyProductWork_bound h).trans
      rw [aksBits, pow_succ' _ 4, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  · rintro ⟨_, _, h, _⟩
    exact traceVerify_sound h

/-- On composite inputs of at least five, the very first seed query
already forces an exhaustive scan. This is a statement about this code. -/
theorem traceProofSeed_composite {n : ℕ} (hn : 5 ≤ n) (hc : ¬ n.Prime) :
    traceProofSeed n = 0 ∧ traceFirstChecks n = n+2 := by
  obtain ⟨hf, hw⟩ := traceFirst_composite hn hc
  exact ⟨by simp [traceProofSeed, hf], hw⟩

/-- No sixth-power ceiling can hold for the unguarded scan itself.
Use growing even inputs, so each run exhausts the search. -/
theorem trace_search_above_six (C bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ ¬n.Prime ∧ C * aksBits n ^ 6 < traceFirstChecks n := by
  let k := C * 9^6 + bound + 1
  let n := 2^(8*k)
  have hk : 1 ≤ k := by unfold k; omega
  have hkn : k < n := (Nat.lt_two_pow_self (n := k)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h5 : 5 ≤ n := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : ¬ n.Prime := by
    intro hp
    have h := (hp.pow_eq_iff.mp (show 2^(8*k) = n from rfl)).2
    omega
  refine ⟨n, by unfold k at hkn; omega, hc, ?_⟩
  rw [(traceFirst_composite h5 hc).2]
  have hb : aksBits n ≤ 9 * 2^k := by
    rw [aksBits, show n = 2^(8*k) from rfl, Nat.log2_two_pow]
    have h := Nat.lt_two_pow_self (n := k)
    omega
  calc
    _ ≤ C * (9 * 2^k)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 6)
    _ = C * 9^6 * (2^k)^6 := by rw [mul_pow, mul_assoc]
    _ ≤ (2^k)^2 * (2^k)^6 := by
      have h : C * 9^6 ≤ 2^k := le_trans (by unfold k; omega) (Nat.lt_two_pow_self (n := k)).le
      exact Nat.mul_le_mul_right _ (h.trans (Nat.le_self_pow (by decide) _))
    _ = n := by rw [← pow_add, ← pow_mul, mul_comm k]
    _ < n + 2 := by omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceVerify_complete
#print axioms CompactDualSpectrum.traceRecursivePrime_iff
#print axioms CompactDualSpectrum.trace_fifth_power_certificate
#print axioms CompactDualSpectrum.traceProofSeed_composite
#print axioms CompactDualSpectrum.trace_search_above_six
