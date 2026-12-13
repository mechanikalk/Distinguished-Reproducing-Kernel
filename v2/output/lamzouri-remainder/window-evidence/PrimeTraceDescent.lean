import PrimeTraceBranch

/-!
# One recursive call per level with no supplied data

First try small factors of both neighbours. If those fail, try to use the
untested cofactor of n−1 as a prime. Check the projected cofactor alone
or use it with the small factors. In either case it must pass a recursive
primality proof. A negative result means that this search was inconclusive.
-/

namespace CompactDualSpectrum

/-- Only recurse on shorter inputs. The list-length guard also bounds
the work of an unsuccessful test on a composite cofactor. -/
def traceExtend (n : ℕ) (s : List ℕ × ℕ) : Bool :=
  decide (1 < s.2 ∧ s.2 < n ∧ s.1.length + 1 ≤ aksBits (n+2)) &&
    (traceIndicesCheck n (n-1) [s.2] ||
     traceIndicesCheck n (n-1) (s.2 :: s.1))

def traceDescend : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n =>
    if n < 5 then decide (n = 2 ∨ n = 3)
    else if traceQuick n then true
    else
      let s := traceSmallSplit n
      traceExtend n s && traceDescend fuel s.2

def traceAuto (n : ℕ) : Bool := traceDescend (aksBits n) n

theorem traceDescend_prime {n fuel : ℕ} (h : traceDescend fuel n = true) : n.Prime := by
  induction fuel generalizing n with
  | zero => contradiction
  | succ fuel ih =>
    rw [traceDescend] at h
    split at h
    · rcases of_decide_eq_true h with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    · next hn =>
      split at h
      · next hq => exact traceQuick_prime hq
      · simp only [traceExtend, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨_, hc⟩, hd⟩ := h
        have hm := ih hd
        have h1 : 1 < n := by omega
        rcases hc with h | h
        · exact traceIndicesCheck_prime h1 (List.forall_mem_singleton.mpr hm) h
        · exact traceIndicesCheck_prime h1
            (List.forall_mem_cons.mpr ⟨hm, (traceSmallFactors_spec h1).1⟩) h

theorem traceAuto_prime {n : ℕ} (h : traceAuto n = true) : n.Prime :=
  traceDescend_prime h

theorem traceAuto_miss {n : ℕ} (hn : 5 ≤ n) (ht : traceQuick n = false)
    (hc : ¬ Nat.Prime (traceSmallSplit n).2) : traceAuto n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [traceAuto, aksBits, traceDescend, if_neg (by omega), if_neg (by simp [ht])] at h
  exact hc (traceDescend_prime (Bool.and_eq_true_iff.mp h).2)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceDescend_prime
#print axioms CompactDualSpectrum.traceAuto_prime
#print axioms CompactDualSpectrum.traceAuto_miss
