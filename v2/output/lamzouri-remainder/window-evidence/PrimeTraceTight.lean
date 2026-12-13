import PrimeTraceRecursion

/-!
# A fourth-power charge for the entire verification tree

At each accepted internal node n, there are m ≥ 2 children. Write L
for the floor of log₂ n. The child logarithms sum to at most L, and
each is at most L + 1 - m. The resulting saving in the sum of fourth
powers pays for all m + 1 local traces. This removes the depth factor
from the verification budget, with the same exclusions for constructing
and indexing the certificate.
-/

namespace CompactDualSpectrum

variable {seed : ℕ → ℕ} {fs : ℕ → List ℕ} {fuel n : ℕ}

private theorem trace_node_children (hn : 5 ≤ n)
    (h : traceVerify seed fs (fuel + 1) n = true) : 2 ≤ (fs n).length := by
  haveI : NeZero n := ⟨by omega⟩
  have ho := (traceVerify_sound h).eq_two_or_odd.resolve_left (by omega)
  have h2 : 2 ∣ n - 1 := by omega
  obtain ⟨_, ht, hc⟩ := (traceVerify_succ_iff hn).mp h
  have he := ((traceOrderCheck_iff _ _ _ _).mp ht).1
  cases hfs : fs n with
  | nil => rw [hfs, List.prod_nil] at he; omega
  | cons q qs =>
    cases qs with
    | nil =>
      have hp := traceVerify_sound (hc q (by rw [hfs]; exact List.mem_cons_self))
      rw [hfs, List.prod_singleton] at he
      have := (Nat.dvd_prime hp).mp (by rwa [he] : 2 ∣ q)
      omega
    | cons => simp

private theorem trace_child_logs (qs : List ℕ) (hp : ∀ q ∈ qs, Nat.Prime q) :
    qs.length ≤ (qs.map Nat.log2).sum ∧
      ∀ q ∈ qs, q.log2 + qs.length ≤ (qs.map Nat.log2).sum + 1 := by
  induction qs with
  | nil => simp
  | cons a qs ih =>
    have ha := hp a List.mem_cons_self
    have hl : 1 ≤ a.log2 := (Nat.le_log2 ha.ne_zero).mpr ha.two_le
    obtain ⟨hlen, hmax⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · have := hmax q hq
      omega

private theorem trace_leaf_fourth (hp : n.Prime) : 1 ≤ 3 * n.log2 ^ 4 := by
  have hlog : 1 ≤ n.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
  exact Nat.mul_pos (by decide) (Nat.pow_pos hlog)

/-- The charge of an accepted tree is bounded independently of fuel. -/
theorem traceVerifyWork_fourth (h : traceVerify seed fs fuel n = true) :
    traceVerifyWork fs fuel n ≤ 3 * n.log2 ^ 4 := by
  induction fuel generalizing n with
  | zero => exact trace_leaf_fourth (traceVerify_sound h)
  | succ fuel ih =>
    rw [traceVerifyWork]
    split
    · exact trace_leaf_fourth (traceVerify_sound h)
    · next hn =>
      have hn' := le_of_not_gt hn
      have hm := trace_node_children hn' h
      obtain ⟨hlen, hsum⟩ := traceVerify_factor_logs hn' h
      have hc := ((traceVerify_succ_iff hn').mp h).2.2
      have hmax := (trace_child_logs (fs n) (fun q hq => traceVerify_sound (hc q hq))).2
      let D := n.log2 + 1 - (fs n).length
      let C := 3 * D * n.log2 ^ 2
      have hcost (q : ℕ) (hq : q ∈ fs n) :
          traceVerifyWork fs fuel q ≤ C * q.log2 := by
        have := hmax q hq
        have hqD : q.log2 ≤ D := by unfold D; omega
        have hqL : q.log2 ≤ n.log2 := by omega
        calc
          _ ≤ 3 * q.log2 ^ 4 := ih (hc q hq)
          _ = 3 * q.log2 * q.log2 ^ 2 * q.log2 := by ring
          _ ≤ C * q.log2 := Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hqD) (Nat.pow_le_pow_left hqL 2))
      have hchildren : ((fs n).map (traceVerifyWork fs fuel)).sum ≤ C * n.log2 := by
        calc
          _ ≤ ((fs n).map fun q => C * q.log2).sum := List.sum_le_sum hcost
          _ = C * ((fs n).map Nat.log2).sum := by rw [List.sum_map_mul_left]
          _ ≤ _ := Nat.mul_le_mul_left C hsum
      have hgap : (1 + (fs n).length) + 3 * D ≤ 3 * n.log2 := by unfold D; omega
      calc
        _ ≤ (1 + (fs n).length) * n.log2 ^ 3 + C * n.log2 := Nat.add_le_add_left hchildren _
        _ = (1 + (fs n).length + 3 * D) * n.log2 ^ 3 := by unfold C; ring
        _ ≤ 3 * n.log2 * n.log2 ^ 3 := Nat.mul_le_mul_right _ hgap
        _ = _ := by ring

theorem traceVerifyProductWork_fourth (h : traceVerify seed fs fuel n = true) :
    traceVerifyProductWork seed fs fuel n ≤ 9 * n.log2 ^ 4 := by
  apply (traceVerifyProductWork_le seed fs fuel n).trans
  apply (Nat.mul_le_mul_left 3 (traceVerifyWork_fourth h)).trans
  exact le_of_eq (by ring)

/-- A verification statement about provided data. The exhaustive generator
still has the search lower bound proved in PrimeTraceRecursion. -/
theorem trace_fourth_power_certificate (n : ℕ) :
    n.Prime ↔ ∃ seed : ℕ → ℕ, ∃ fs : ℕ → List ℕ,
      traceVerify seed fs n.log2 n = true ∧
      traceVerifyWork fs n.log2 n ≤ 3 * n.log2 ^ 4 ∧
      traceVerifyProductWork seed fs n.log2 n ≤ 9 * n.log2 ^ 4 := by
  constructor
  · intro hp
    have h := traceVerify_complete hp le_rfl
    exact ⟨_, _, h, traceVerifyWork_fourth h, traceVerifyProductWork_fourth h⟩
  · rintro ⟨_, _, h, _, _⟩
    exact traceVerify_sound h

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceVerifyWork_fourth
#print axioms CompactDualSpectrum.traceVerifyProductWork_fourth
#print axioms CompactDualSpectrum.trace_fourth_power_certificate
