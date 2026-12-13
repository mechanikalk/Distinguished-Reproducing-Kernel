import PrimeTraceSeedCount
import PrimeTraceSeedSize
import PrimeTraceStrip

/-!
# Deterministic discovery of a trace escaping any short period

For a prime input n ≥ 5, every positive r ≤ √n misses a split trace
from bases 1 through 4096 floor(log₂ n)². This result is uniform in r.
It requires no factorization, randomness, or zeta hypotheses.
-/

namespace CompactDualSpectrum

def traceSeedLimit (n : ℕ) : ℕ := min (n-1) (4096*n.log2^2)

theorem trace_seed_blocks {h : ℕ} (hh : 18 ≤ h) :
    ∃ t k c : ℕ, 0 < t ∧ 0 < k ∧ 2^t ≤ 4096*h^2 ∧
      t*k ≤ h ∧ h+1 ≤ 2*(c*k) ∧ 2^c*k*t ≤ 2^(t-1) := by
  by_cases hhi : 128 ≤ h
  · obtain ⟨b,k,hb,hk,ht,hr,hc,hu⟩ := trace_seed_numbers hhi
    exact ⟨2*b,k,b+4,by omega,hk,ht,hr,hc,hu⟩
  have pack (lo hi t k c : ℕ) (hl : lo ≤ h) (hu : h ≤ hi)
      (hp : 0 < t ∧ 0 < k ∧ 2^t ≤ 4096*lo^2 ∧ t*k ≤ lo ∧
        hi+1 ≤ 2*(c*k) ∧ 2^c*k*t ≤ 2^(t-1)) :
      0 < t ∧ 0 < k ∧ 2^t ≤ 4096*h^2 ∧ t*k ≤ h ∧
        h+1 ≤ 2*(c*k) ∧ 2^c*k*t ≤ 2^(t-1) := by
    obtain ⟨a,b,d,e,f,g⟩ := hp
    exact ⟨a,b,d.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)),
      e.trans hl,(Nat.succ_le_succ hu).trans f,g⟩
  by_cases h23 : h ≤ 23
  · exact ⟨18,1,12,pack 18 23 _ _ _ (by omega) (by omega) (by decide)⟩
  by_cases h29 : h ≤ 29
  · exact ⟨21,1,15,pack 24 29 _ _ _ (by omega) (by omega) (by decide)⟩
  by_cases h35 : h ≤ 35
  · exact ⟨15,2,9,pack 30 35 _ _ _ (by omega) (by omega) (by decide)⟩
  by_cases h43 : h ≤ 43
  · exact ⟨18,2,11,pack 36 43 _ _ _ (by omega) (by omega) (by decide)⟩
  by_cases h59 : h ≤ 59
  · exact ⟨22,2,15,pack 44 59 _ _ _ (by omega) (by omega) (by decide)⟩
  by_cases h77 : h ≤ 77
  · exact ⟨20,3,13,pack 60 77 _ _ _ (by omega) (by omega) (by decide)⟩
  by_cases h95 : h ≤ 95
  · exact ⟨24,3,16,pack 78 95 _ _ _ (by omega) (by omega) (by decide)⟩
  exact ⟨24,4,16,pack 96 127 _ _ _ (by omega) (by omega) (by decide)⟩

theorem trace_seed_escape {n r : ℕ} [hn : Fact n.Prime] (hn5 : 5 ≤ n)
    (hr : 0 < r) (hs : r ≤ n.sqrt) :
    ∃ a : ℕ, 0 < a ∧ a ≤ traceSeedLimit n ∧ (a : ZMod n)^r ≠ 1 := by
  have hp := hn.out
  by_contra! hall
  have hlarge : 4096*n.log2^2 < n-1 := by
    by_contra! hsmall
    obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod n)ˣ)
    have ho : orderOf (g : ZMod n) = n - 1 := by
      rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]
    have hval := ZMod.val_lt (g : ZMod n)
    have hpos : 0 < (g : ZMod n).val := Nat.pos_of_ne_zero (by
      intro he
      have h := ZMod.natCast_zmod_val (g : ZMod n)
      rw [he, Nat.cast_zero] at h
      exact g.ne_zero h.symm)
    have h := hall _ hpos (by rw [traceSeedLimit, min_eq_left hsmall]; omega)
    rw [ZMod.natCast_zmod_val, ← orderOf_dvd_iff_pow_eq_one, ho] at h
    have := Nat.le_of_dvd hr h
    have := traceOrder_size hn5
    omega
  have hl : 18 ≤ n.log2 := by
    by_contra! hh
    have hu := Nat.lt_log2_self (n := n)
    have hlo : 1 ≤ n.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
    by_cases h : n.log2 ≤ 11
    · have := hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n.log2 + 1 ≤ 12))
      have := Nat.pow_le_pow_left hlo 2
      omega
    · have := hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n.log2 + 1 ≤ 18))
      have := Nat.pow_le_pow_left (show 12 ≤ n.log2 by omega) 2
      omega
  obtain ⟨t,k,c,ht,hk,hb,hw,he,hc⟩ := trace_seed_blocks hl
  obtain ⟨A,hA,hpA⟩ := trace_seed_pool ht
  have hpow : 2^n.log2 < n := by
    apply lt_of_le_of_ne (Nat.log2_self_le hp.ne_zero)
    intro hx
    have := (hp.pow_eq_iff.mp hx).2
    omega
  have hlt : (2^t)^k < n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hw).trans_lt hpow
  have hroot := trace_seed_root_bound hr hpA hlt (fun a ha =>
    hall _ (hpA a ha).1.pos (by
      have := (hpA a ha).2.trans hb
      unfold traceSeedLimit
      omega))
  have hcount : 2^c*k ≤ A.card := Nat.le_of_mul_le_mul_right
    ((hc.trans hA).trans (le_of_eq (mul_comm t A.card))) ht
  have hsq := Nat.pow_le_pow_left ((trace_choose_lower (by positivity) hcount).trans hroot) 2
  have hu : n < ((2^c)^k)^2 := by
    rw [← pow_mul, ← pow_mul, mul_comm k 2, mul_left_comm c 2]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) he)
  have hlo : r^2 ≤ n := (Nat.pow_le_pow_left hs 2).trans (by rw [sq]; exact Nat.sqrt_le _)
  exact hu.not_ge (hsq.trans hlo)

/-- Each necessary increase can be witnessed by a fresh small base.
Only a harmonic at r is needed to locate it. -/
theorem trace_fresh_mode {n r : ℕ} [Fact n.Prime] (hn : 5 ≤ n)
    (hr : 0 < r) (hs : r ≤ n.sqrt) :
    ∃ a : ℕ, 0 < a ∧ a ≤ traceSeedLimit n ∧
      traceFast (traceSplitSeed n a : ZMod n) r ≠ 2 := by
  obtain ⟨a, ha, hb, h⟩ := trace_seed_escape hn hr hs
  have han : a < n := by unfold traceSeedLimit at hb; omega
  exact ⟨a,ha,hb,(traceSplit_return ha han r).not.mpr h⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_seed_blocks
#print axioms CompactDualSpectrum.trace_seed_escape
#print axioms CompactDualSpectrum.trace_fresh_mode
