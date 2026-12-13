import PrimeTraceWitness
import PrimeTraceSeedBudget

/-!
# Finding a fresh witness without factor data

The argument n need only be prime in the completeness theorem. The
program accepts any modulus. Its only other input is a proposed period.
Even when the proposed period was chosen adaptively, every prime has an
escape within the limit. The witness forces an increase, but does not
by itself compute the new order.
-/

namespace CompactDualSpectrum

private def probeSeed (n r : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel+1, a =>
    if traceFast (traceSplitSeed n a : ZMod n) r = 2 then probeSeed n r fuel (a+1)
    else some a

def traceFresh (n r : ℕ) : Option ℕ := probeSeed n r (traceSeedLimit n) 1

private theorem probeSeed_spec (n r fuel i : ℕ) :
    (∃ a, probeSeed n r fuel i = some a ∧ i ≤ a ∧ a < i + fuel ∧
      traceFast (traceSplitSeed n a : ZMod n) r ≠ 2 ∧
      ∀ j : ℕ, i ≤ j → j < a → traceFast (traceSplitSeed n j : ZMod n) r = 2) ∨
    (probeSeed n r fuel i = none ∧
      ∀ j : ℕ, i ≤ j → j < i+fuel → traceFast (traceSplitSeed n j : ZMod n) r = 2) := by
  induction fuel generalizing i with
  | zero => exact .inr ⟨rfl,by intros; omega⟩
  | succ fuel ih =>
    rw [probeSeed]
    split
    · next h =>
      rcases ih (i+1) with ⟨a,ha,hl,hu,he,hj⟩ | ⟨hno,hj⟩
      · refine .inl ⟨a,ha,by omega,by omega,he,?_⟩
        intro j h1 h2
        by_cases hi : j=i
        · exact hi.symm ▸ h
        · exact hj j (by omega) h2
      · refine .inr ⟨hno,?_⟩
        intro j h1 h2
        by_cases hi : j=i
        · exact hi.symm ▸ h
        · exact hj j (by omega) (by omega)
    · next h => exact .inl ⟨i,rfl,le_rfl,by omega,h,by intros; omega⟩

/-- The least escaping base is found without factoring n−1. The
last inequality charges the actual number of probes times the exact
number of ladder products per probe times the squared modulus width. -/
theorem traceFresh_guarantee {n r : ℕ} (hp : n.Prime) (hn : 5 ≤ n)
    (hr : 0 < r) (hs : r ≤ n.sqrt) :
    ∃ a : ℕ, traceFresh n r = some a ∧ 0 < a ∧ a < n ∧ a ≤ 4096*n.log2^2 ∧
      (a : ZMod n)^r ≠ 1 ∧ (∀ j : ℕ, 0 < j → j < a → (j : ZMod n)^r = 1) ∧
      a * traceFastProducts (0 : ZMod n) r * aksBits n^2 ≤ 8192 * aksBits n^5 := by
  haveI : Fact n.Prime := ⟨hp⟩
  rcases probeSeed_spec n r (traceSeedLimit n) 1 with ⟨a,h,hl,hu,he,hall⟩ | ⟨_,hall⟩
  · unfold traceSeedLimit at hu
    have han : a < n := by omega
    have hb : a ≤ 4096*n.log2^2 := by omega
    refine ⟨a,h,hl,han,hb,(traceSplit_return hl han r).not.mp he,?_,?_⟩
    · exact fun j hj ha => (traceSplit_return hj (ha.trans han) r).mp (hall j hj ha)
    · have hc := traceFastProducts_le_of_le (0 : ZMod n) (hs.trans (Nat.sqrt_le_self n))
      have hw : traceFastProducts (0 : ZMod n) r ≤ 2 * aksBits n := by unfold aksBits; omega
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (trace_seed_setup_le hb) hw)).trans
        (le_of_eq (by ring))
  · obtain ⟨a,h1,h2,h3⟩ := trace_fresh_mode hn hr hs
    exact (h3 (hall a h1 (by omega))).elim

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceFresh_guarantee
