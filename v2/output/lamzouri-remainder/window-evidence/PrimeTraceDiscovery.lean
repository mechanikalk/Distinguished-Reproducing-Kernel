import PrimeTraceWitness
import PrimeTraceGrow
import PrimeTraceSeedBudget

/-!
# Bounded harmonic witness discovery given the factors of n−1

The state r is a common multiple of all orders found so far, initially 1.
A returning seed costs one probe. On a non-return, strip the factors and
certify the new order via prime-index tests, including the third index
whenever 3 divides that order. Update r by lcm. Each update doubles r
or better, and every prime factor p of n must satisfy r ∣ p−1.

The executable records how many seeds and how many factor scans it used.
There is no exhaustive retry. Obtaining the factor list is separate.
-/

namespace CompactDualSpectrum

structure TraceResult where
  accepts : Bool
  probes : ℕ
  scans : ℕ
  deriving Repr

/-- The counter for scans includes the failed scan on rejection. -/
def traceSweep (n : ℕ) (qs : List ℕ) : ℕ → ℕ → ℕ → ℕ → TraceResult
  | 0, a, r, g => ⟨decide (n.sqrt < r), a-1, g⟩
  | fuel+1, a, r, g =>
    if n.sqrt < r then ⟨true, a-1, g⟩
    else if traceFast (traceSplitSeed n a : ZMod n) r = 2 then
      traceSweep n qs fuel (a+1) r g
    else if n.log2 ≤ g then ⟨false, a, g⟩
    else
      let s := traceOrderCandidate n a qs
      let t := Nat.lcm r s
      if traceGrowOK n a s qs = true ∧ 2*r ≤ t then
        traceSweep n qs fuel (a+1) t (g+1)
      else ⟨false, a, g+1⟩

def traceDiscovery (n : ℕ) (qs : List ℕ) : TraceResult :=
  traceSweep n qs (traceSeedLimit n) 1 1 0

def traceDiscover (n : ℕ) (qs : List ℕ) : Bool := (traceDiscovery n qs).accepts

private theorem trace_large_common {n r : ℕ} (hn : 5 ≤ n) (hr : n.sqrt < r)
    (hd : ∀ p : ℕ, p.Prime → p ∣ n → r ∣ p-1) : n.Prime := by
  by_contra h
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by omega) h)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hd _ hp (Nat.minFac_dvd n))
  omega

private theorem sweep_sound {n fuel a r g : ℕ} {qs : List ℕ}
    (hn : 5 ≤ n) (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q)
    (hd : ∀ p : ℕ, p.Prime → p ∣ n → r ∣ p-1)
    (h : (traceSweep n qs fuel a r g).accepts = true) : n.Prime := by
  haveI : NeZero n := ⟨by omega⟩
  induction fuel generalizing a r g with
  | zero =>
    simp only [traceSweep, decide_eq_true_eq] at h
    exact trace_large_common hn h hd
  | succ fuel ih =>
    rw [traceSweep] at h
    split at h
    · next he => exact trace_large_common hn he hd
    split at h
    · exact ih hd h
    split at h
    · contradiction
    dsimp only at h
    split at h
    · next hg =>
      apply ih _ h
      intro p hp hpn
      exact Nat.lcm_dvd (hd p hp hpn) (traceGrowOK_dvd hprod hq hg.1 hp hpn)
    · contradiction

private theorem trace_double_lcm {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : ¬ s ∣ r) : 2*r ≤ Nat.lcm r s := by
  have hl := Nat.lcm_pos hr hs
  obtain ⟨d, hd⟩ := Nat.dvd_lcm_left r s
  have ht : 2 ≤ d := by
    rcases d with _ | _ | d
    · rw [hd, mul_zero] at hl; omega
    · rw [Nat.zero_add, mul_one] at hd
      exact (h (hd ▸ Nat.dvd_lcm_right r s)).elim
    · omega
  rw [hd, mul_comm 2]
  exact Nat.mul_le_mul_left _ ht

private theorem trace_room {n r g : ℕ} (hn : 5 ≤ n) (hs : r ≤ n.sqrt)
    (hg : 2^g ≤ r) : g < n.log2 := by
  have ht : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hr := (Nat.mul_le_mul hs ht).trans (Nat.sqrt_le _)
  exact (Nat.le_log2 (by omega : n ≠ 0)).mpr (by
    rw [pow_succ]; exact (Nat.mul_le_mul_right 2 hg).trans hr)

private theorem sweep_complete {n fuel a r g : ℕ} [Fact n.Prime] {qs : List ℕ}
    (hn : 5 ≤ n) (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q)
    (ha : 0 < a) (hf : a + fuel = traceSeedLimit n + 1) (hg : 2^g ≤ r)
    (hprev : ∀ b : ℕ, 0 < b → b < a → orderOf (b : ZMod n) ∣ r) :
    (traceSweep n qs fuel a r g).accepts = true := by
  induction fuel generalizing a r g with
  | zero =>
    simp only [traceSweep, decide_eq_true_eq]
    by_contra! hs
    obtain ⟨b,hb,hb',he⟩ := trace_seed_escape hn (lt_of_lt_of_le (by positivity) hg) hs
    exact he (orderOf_dvd_iff_pow_eq_one.mp (hprev b hb (by omega)))
  | succ fuel ih =>
    have han : a < n := by unfold traceSeedLimit at hf; omega
    rw [traceSweep]
    split
    · rfl
    · next hs =>
      split
      · next h =>
        apply ih (by omega) (by omega) hg
        intro b hb hba
        rcases Nat.lt_or_eq_of_le (by omega : b ≤ a) with he | rfl
        · exact hprev b hb he
        · rw [orderOf_dvd_iff_pow_eq_one]
          exact (traceSplit_return ha han r).mp h
      · next h =>
        rw [if_neg (trace_room hn (by omega) hg).not_ge]
        let s := traceOrderCandidate n a qs
        have he : s = orderOf (a : ZMod n) := traceOrderCandidate_eq ha han hprod hq
        have hnd : ¬s ∣ r := by
          rw [he, orderOf_dvd_iff_pow_eq_one]
          exact (traceSplit_return ha han r).not.mp h
        have ok := traceGrowOK_prime ha han hprod hq
        have hs' : 0 < s := ((traceGrowOK_iff ..).mp ok).2.1
        have grow := trace_double_lcm (lt_of_lt_of_le (by positivity) hg) hs' hnd
        dsimp only
        rw [if_pos (And.intro ok grow)]
        apply ih (by omega) (by omega)
        · rw [pow_succ']
          exact (Nat.mul_le_mul_left 2 hg).trans grow
        · intro b hb hba
          rcases Nat.lt_or_eq_of_le (by omega : b ≤ a) with hl | hl
          · exact (hprev b hb hl).trans (Nat.dvd_lcm_left _ _)
          · rw [hl, ← he]
            exact Nat.dvd_lcm_right _ _

/-- A decision theorem for any supplied complete prime factor list.
Neither the order nor a successful seed is supplied. -/
theorem traceDiscover_iff {n : ℕ} {qs : List ℕ} (hn : 5 ≤ n)
    (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q) :
    traceDiscover n qs = true ↔ n.Prime := by
  constructor
  · exact fun h => sweep_sound hn hprod hq (fun _ _ _ => one_dvd _) h
  · intro hp
    haveI : Fact n.Prime := ⟨hp⟩
    exact sweep_complete hn hprod hq (by decide) (by omega) (by decide) (by intros; omega)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceDiscover_iff
