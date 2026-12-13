import PrimeTraceCases
import PrimeTraceDecision
import PrimeTraceDescentWork

/-!
# A positive and a negative test of bounded recursion

The two primes below have the four specified signs. In the first case
the missing large factor is itself prime and automatic descent succeeds.
In the second, both residual factors are composite. Even full order of b
does not supply a factorization of the predecessor.
-/

namespace CompactDualSpectrum

open GridComparison

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem trace_auto_gain :
    (traceSmallSplit 2147509337).2 = 815923 ∧ traceQuick 2147509337 = false ∧
    traceQuick 815923 = true ∧ traceAuto 2147509337 = true ∧ Nat.Prime 2147509337 := by
  have he : traceSmallSplit 2147509337 = ([2,2,2,7,47], 815923) := by decide +kernel
  have hf : traceQuick 815923 = true := by decide +kernel
  have ha : traceAuto 2147509337 = true := by
    rw [traceAuto, show aksBits 2147509337 = 32 by decide +kernel,
      traceDescend, if_neg (by decide), if_neg (by rw [traceCases_short.2.2]; decide)]
    simp only [he]
    rw [Bool.and_eq_true]
    exact ⟨by decide +kernel, by rw [traceDescend, if_neg (by decide), if_pos hf]⟩
  exact ⟨by rw [he], traceCases_short.2.2, hf, ha, traceAuto_prime ha⟩

private theorem prime133187 : Nat.Prime 133187 := by
  have h : Nat.Prime 66593 := by
    apply traceOrderCheck_prime (n := 66593) (x := 8) (qs := [2,2,2,2,2,2081])
      (r := 66592) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  apply traceOrderCheck_prime (n := 133187) (x := 4) (qs := [2,66593])
    (r := 133186) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact Nat.prime_two
  · exact h

theorem trace_outside_order :
    traceOrderCheck 2149105433 bR.toNat 2149105432 [2,2,2,2017,133187] = true ∧
    traceOrderCheck 2149105433 xR 2149105432 [2,2,2,2017,133187] = true ∧
    Nat.Prime 2149105433 := by
  have hb : traceOrderCheck 2149105433 bR.toNat 2149105432 [2,2,2,2017,133187] = true := by
    decide +kernel
  exact ⟨hb, by decide +kernel, traceOrderCheck_prime (by decide +kernel)
    (by decide +kernel) (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> first | exact prime133187 | decide +kernel) hb⟩

theorem trace_residual_composites :
    (traceSmallFactors 2149105433).prod = 8 ∧
    (traceSmallSplit 2149105433).2 = 2017 * 133187 ∧
    (traceSmallFactors 2149105435).prod = 42 ∧
    (traceSmallSplit 2149105435).2 = 6247 * 8191 := by
  decide +kernel

/-- Concrete failure of coverage with all four signs, even though
independent full-order proofs exist for *both* preferred seeds. -/
theorem trace_bounded_incomplete :
    Nat.Prime 2149105433 ∧ traceFourNegative 2149105433 ∧
    traceGuard 2149105433 = true ∧ traceAuto 2149105433 = false ∧
    traceCombined 2149105433 = none := by
  have hp := trace_outside_order.2.2
  obtain ⟨hm, hf, hh, _⟩ := trace_residual_composites
  have hq := traceQuick_short (n := 2149105433)
    (by rw [hm]; decide +kernel) (by rw [hh]; decide +kernel)
  have ha := traceAuto_miss (by decide +kernel) hq (by
    rw [hf]
    exact Nat.not_prime_mul (by decide) (by decide))
  have hs := traceCases_matched 2149105433 (by simp)
  refine ⟨hp, hs.2.2.1, traceGuard_prime hp, ha, ?_⟩
  have ht : traceAttempt 2149105433 = none := by
    rw [traceAttempt, if_neg (by decide), if_neg (by decide), traceGuard_prime hp,
      if_neg (by decide), ha, if_neg (by decide)]
  rw [traceCombined, ht]
  exact hs.2.2.2

/-- The tempting total algorithm that rejects on exhaustion is wrong. -/
theorem trace_no_timeout_decision :
    ¬ ∀ n : ℕ, (traceCombined n).getD false = true ↔ n.Prime := by
  intro h
  have he := (h 2149105433).mpr trace_bounded_incomplete.1
  rw [trace_bounded_incomplete.2.2.2.2] at he
  contradiction

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_auto_gain
#print axioms CompactDualSpectrum.trace_outside_order
#print axioms CompactDualSpectrum.trace_residual_composites
#print axioms CompactDualSpectrum.trace_bounded_incomplete
#print axioms CompactDualSpectrum.trace_no_timeout_decision
