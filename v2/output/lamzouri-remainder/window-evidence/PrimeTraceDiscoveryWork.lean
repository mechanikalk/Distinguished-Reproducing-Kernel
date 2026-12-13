import PrimeTraceDiscovery

/-!
# Cost of the actual bounded search

The counters come from the executable traceSweep. A scan is charged for
one full pass over the factors to strip the order and a second pass with
two traces per factor to certify it. The estimate applies even to rejected
inputs. The factor list is supplied and already certified.
-/

namespace CompactDualSpectrum

private theorem sweep_counts (n : ℕ) (qs : List ℕ) (fuel a r g : ℕ)
    (hg : g ≤ n.log2) :
    (ha : 0 < a) → (traceSweep n qs fuel a r g).probes + 1 ≤ a + fuel ∧
    (traceSweep n qs fuel a r g).scans ≤ n.log2 := by
  intro ha
  induction fuel generalizing a r g with
  | zero => simp only [traceSweep]; omega
  | succ fuel ih =>
    rw [traceSweep]
    split
    · simp only; omega
    split
    · simpa only [show a+1+fuel = a+(fuel+1) by omega] using ih (a+1) r g hg (by omega)
    split
    · simp only; omega
    dsimp only
    split
    · simpa only [show a+1+fuel = a+(fuel+1) by omega] using
        ih (a+1) (Nat.lcm r (traceOrderCandidate n a qs)) (g+1) (by omega) (by omega)
    · simp only; omega

theorem trace_factor_length {n : ℕ} {qs : List ℕ} (hn : 1 < n)
    (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q) : qs.length ≤ n.log2 := by
  have h (xs : List ℕ) (hx : ∀ p ∈ xs, Nat.Prime p) : 2^xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hx p List.mem_cons_self).two_le
        (ih (fun q hq => hx q (List.mem_cons_of_mem _ hq)))
  apply (Nat.le_log2 (by omega : n ≠ 0)).mpr
  exact (h qs hq).trans (by omega)

/-- Every search, including one supplied a malformed list, respects
the counter caps. A valid list is needed for the cost per scan. -/
theorem traceDiscovery_counts (n : ℕ) (qs : List ℕ) :
    (traceDiscovery n qs).probes ≤ traceSeedLimit n ∧
    (traceDiscovery n qs).scans ≤ n.log2 := by
  have hc := sweep_counts n qs (traceSeedLimit n) 1 1 0 (by omega) (by omega)
  unfold traceDiscovery
  omega

def traceDiscoveryCalls (n : ℕ) (qs : List ℕ) : ℕ :=
  let s := traceDiscovery n qs
  s.probes + 3 * qs.length * s.scans

def traceDiscoveryWork (n : ℕ) (qs : List ℕ) : ℕ :=
  traceDiscoveryCalls n qs * (2*n.log2+1) * aksBits n ^ 2

theorem traceDiscovery_work {n : ℕ} {qs : List ℕ} (hn : 1 < n)
    (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceDiscoveryCalls n qs ≤ 4099 * aksBits n ^ 2 ∧
    traceDiscoveryWork n qs ≤ 8198 * aksBits n ^ 5 := by
  obtain ⟨ha,hb⟩ := traceDiscovery_counts n qs
  have hprobe := ha.trans (min_le_right _ _)
  have hlen : qs.length ≤ aksBits n :=
    (trace_factor_length hn hprod hq).trans (Nat.le_succ _)
  have hc : traceDiscoveryCalls n qs ≤ (traceDiscovery n qs).probes +
      3 * aksBits n * (traceDiscovery n qs).scans :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen)) _
  exact ⟨hc.trans (trace_seed_calls_le hprobe hb),
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans (trace_seed_budget hprobe hb)⟩

theorem trace_discovery_bounded {n : ℕ} {qs : List ℕ} (hn : 5 ≤ n)
    (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q) :
    (traceDiscover n qs = true ↔ n.Prime) ∧
    traceDiscoveryCalls n qs ≤ 4099 * aksBits n ^ 2 ∧
    traceDiscoveryWork n qs ≤ 8198 * aksBits n ^ 5 :=
  ⟨traceDiscover_iff hn hprod hq, traceDiscovery_work (by omega) hprod hq⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_factor_length
#print axioms CompactDualSpectrum.traceDiscovery_counts
#print axioms CompactDualSpectrum.traceDiscovery_work
#print axioms CompactDualSpectrum.trace_discovery_bounded
