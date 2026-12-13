import PrimeTraceOrder

/-!
# Verification of recursive trace certificates

A node supplies a seed and the complete list of prime factors of n - 1,
including repetitions. The children verify the claimed prime factors.
At 2 and 3 no further data is needed. The index functions represent
an already supplied certificate.
-/

namespace CompactDualSpectrum

def traceVerify (seed : ℕ → ℕ) (fs : ℕ → List ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n = 2 ∨ n = 3)
  | fuel + 1, n =>
    if n < 5 then decide (n = 2 ∨ n = 3)
    else decide (seed n < n) && traceOrderCheck n (seed n) (n - 1) (fs n) &&
      (fs n).all (traceVerify seed fs fuel)

variable {seed : ℕ → ℕ} {fs : ℕ → List ℕ} {fuel n : ℕ}

theorem traceVerify_small (hn : n < 5) :
    traceVerify seed fs fuel n = true ↔ n = 2 ∨ n = 3 := by
  cases fuel <;> simp [traceVerify, hn]

theorem traceVerify_succ_iff (hn : 5 ≤ n) :
    traceVerify seed fs (fuel + 1) n = true ↔
      seed n < n ∧ traceOrderCheck n (seed n) (n - 1) (fs n) = true ∧
        ∀ q ∈ fs n, traceVerify seed fs fuel q = true := by
  simp only [traceVerify, if_neg hn.not_gt, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

theorem traceVerify_sound (h : traceVerify seed fs fuel n = true) : n.Prime := by
  induction fuel generalizing n with
  | zero =>
    rw [traceVerify, decide_eq_true_eq] at h
    rcases h with rfl | rfl <;> decide
  | succ fuel ih =>
    by_cases hn : n < 5
    · rcases (traceVerify_small hn).mp h with rfl | rfl <;> decide
    obtain ⟨_, ht, hc⟩ := (traceVerify_succ_iff (le_of_not_gt hn)).mp h
    exact traceOrderCheck_prime (by omega) (traceOrder_size (by omega))
      (fun q hq => ih (hc q hq)) ht

private theorem trace_factor_pow {qs : List ℕ} (hq : ∀ q ∈ qs, Nat.Prime q) :
    qs.length ≤ (qs.map Nat.log2).sum ∧ 2 ^ (qs.map Nat.log2).sum ≤ qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := hq q List.mem_cons_self
    have hlog : 1 ≤ q.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
    obtain ⟨hlen, hpow⟩ := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    rw [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons, pow_add]
    exact ⟨by omega, Nat.mul_le_mul (Nat.log2_self_le hp.ne_zero) hpow⟩

/-- Counting factors with multiplicity, the total child logarithm is at
most the parent logarithm on every accepted internal node. -/
theorem traceVerify_factor_logs (hn : 5 ≤ n)
    (h : traceVerify seed fs (fuel + 1) n = true) :
    (fs n).length ≤ ((fs n).map Nat.log2).sum ∧ ((fs n).map Nat.log2).sum ≤ n.log2 := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨_, ht, hc⟩ := (traceVerify_succ_iff hn).mp h
  have hprod := ((traceOrderCheck_iff _ _ _ _).mp ht).1
  obtain ⟨hlen, hpow⟩ := trace_factor_pow (qs := fs n)
    (fun q hq => traceVerify_sound (hc q hq))
  exact ⟨hlen, (Nat.le_log2 (NeZero.ne n)).mpr (hpow.trans (hprod.le.trans (Nat.sub_le n 1)))⟩

/-- Verification charge for a supplied tree. A leaf costs one unit.
At an internal node of logarithm L, charge L³ for each modular trace
and associated arithmetic, allowing one full-index trace in addition
to the prime-factor tests. Seed discovery, factoring and index lookup
are excluded. This is a cost model for verification. -/
def traceVerifyWork (fs : ℕ → List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n < 5 then 1
    else (1 + (fs n).length) * n.log2 ^ 3 + ((fs n).map (traceVerifyWork fs fuel)).sum

private theorem trace_sum_work {w : ℕ → ℕ} {C : ℕ} {qs : List ℕ}
    (hw : ∀ q ∈ qs, w q ≤ C * q.log2 ^ 4) :
    (qs.map w).sum ≤ C * (qs.map Nat.log2).sum ^ 4 := by
  have aux (a b : ℕ) : a ^ 4 + b ^ 4 ≤ (a + b) ^ 4 := by
    rw [pow_succ a 3, pow_succ b 3, pow_succ (a + b) 3, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    apply (Nat.add_le_add (hw q List.mem_cons_self)
      (ih (fun r hr => hw r (List.mem_cons_of_mem _ hr)))).trans
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (aux _ _)

private theorem trace_leaf_le (hp : n.Prime) (fuel : ℕ) :
    1 ≤ 2 * (fuel + 1) * n.log2 ^ 4 := by
  have hlog : 1 ≤ n.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
  exact Nat.mul_pos (Nat.mul_pos Nat.two_pos (Nat.succ_pos fuel)) (Nat.pow_pos hlog)

/-- Each level of an accepted verification tree costs at most 2L⁴. -/
theorem traceVerifyWork_le (h : traceVerify seed fs fuel n = true) :
    traceVerifyWork fs fuel n ≤ 2 * (fuel + 1) * n.log2 ^ 4 := by
  induction fuel generalizing n with
  | zero => exact trace_leaf_le (traceVerify_sound h) 0
  | succ fuel ih =>
    rw [traceVerifyWork]
    split
    · exact trace_leaf_le (traceVerify_sound h) _
    · next hn =>
      have hn' := le_of_not_gt hn
      obtain ⟨hlen, hlog⟩ := traceVerify_factor_logs hn' h
      have hc := ((traceVerify_succ_iff hn').mp h).2.2
      have hpos : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
      have hnode : (1 + (fs n).length) * n.log2 ^ 3 ≤ 2 * n.log2 ^ 4 := by
        calc
          _ ≤ (2 * n.log2) * n.log2 ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have hchild := trace_sum_work (qs := fs n) (w := traceVerifyWork fs fuel)
        (C := 2 * (fuel + 1)) (fun q hq => ih (hc q hq))
      apply (Nat.add_le_add hnode
        (hchild.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 4)))).trans
      exact le_of_eq (by ring)

/-- Actual ring-product counters for the full list of traces at a node,
including repeated factors. Early rejection may skip part of this list. -/
def traceOrderProducts (n x : ℕ) (qs : List ℕ) : ℕ :=
  traceFastProducts (x : ZMod n) (n - 1) +
    (qs.map fun q => traceFastProducts (x : ZMod n) ((n - 1) / q)).sum

theorem traceOrderProducts_le (hn : 5 ≤ n) (x : ℕ) (qs : List ℕ) :
    traceOrderProducts n x qs ≤ (1 + qs.length) * (3 * n.log2) := by
  have hlog : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
  have aux (k : ℕ) (hk : k ≤ n) : traceFastProducts (x : ZMod n) k ≤ 3 * n.log2 := by
    rw [traceFastProducts_eq]
    split
    · exact Nat.zero_le _
    · next hk0 =>
      have hle := (Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.log2_self_le hk0).trans hk)
      omega
  rw [traceOrderProducts, add_mul, one_mul]
  apply Nat.add_le_add (aux _ (Nat.sub_le _ _))
  let costs := qs.map fun q => traceFastProducts (x : ZMod n) ((n - 1) / q)
  have hcost (a) (ha : a ∈ costs) : a ≤ 3 * n.log2 := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact aux _ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  simpa only [costs, List.length_map, smul_eq_mul] using
    List.sum_le_card_nsmul costs (3 * n.log2) hcost

/-- Sum the ladder counters with a weight of L² per modular product at
the current modulus. This does not charge the search for a certificate. -/
def traceVerifyProductWork (seed : ℕ → ℕ) (fs : ℕ → List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n < 5 then 0
    else traceOrderProducts n (seed n) (fs n) * n.log2 ^ 2 +
      ((fs n).map (traceVerifyProductWork seed fs fuel)).sum

/-- The verification model dominates the weighted product counters up to
a constant, including when all candidate traces are evaluated. -/
theorem traceVerifyProductWork_le (seed : ℕ → ℕ) (fs : ℕ → List ℕ) (fuel n : ℕ) :
    traceVerifyProductWork seed fs fuel n ≤ 3 * traceVerifyWork fs fuel n := by
  induction fuel generalizing n with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [traceVerifyProductWork, traceVerifyWork]
    split
    · exact Nat.zero_le _
    · next hn =>
      rw [mul_add]
      apply Nat.add_le_add
      · apply (Nat.mul_le_mul_right _ (traceOrderProducts_le (le_of_not_gt hn) (seed n)
          (fs n))).trans
        exact le_of_eq (by ring)
      · rw [← List.sum_map_mul_left]
        exact List.sum_le_sum (fun q _ => ih q)

theorem traceVerifyProductWork_bound (h : traceVerify seed fs fuel n = true) :
    traceVerifyProductWork seed fs fuel n ≤ 6 * (fuel + 1) * n.log2 ^ 4 := by
  apply (traceVerifyProductWork_le seed fs fuel n).trans
  apply (Nat.mul_le_mul_left 3 (traceVerifyWork_le h)).trans
  exact le_of_eq (by ring)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceVerify_small
#print axioms CompactDualSpectrum.traceVerify_succ_iff
#print axioms CompactDualSpectrum.traceVerify_sound
#print axioms CompactDualSpectrum.traceVerify_factor_logs
#print axioms CompactDualSpectrum.traceVerifyWork_le
#print axioms CompactDualSpectrum.traceOrderProducts_le
#print axioms CompactDualSpectrum.traceVerifyProductWork_le
#print axioms CompactDualSpectrum.traceVerifyProductWork_bound
