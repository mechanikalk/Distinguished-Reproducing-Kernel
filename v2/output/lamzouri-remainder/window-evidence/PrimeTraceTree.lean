import PrimeTraceTreeNode
import PrimeTraceSplitModes
import PrimeTraceThirdGuard

/-!
# Automatic two-child search with a third-index screen

No supplied witnesses or factors, and no exhaustive retry. The Option
answer separates a proved negative result from an unresolved search.
The second component is a charge for scheduled trial steps and weighted
trace products. It does not measure all bit operations.
-/

namespace CompactDualSpectrum

/-- For a prime above 2 the base-2 split mode also returns at the
full predecessor. This inexpensive test runs before cofactor recursion. -/
def traceFourierGuard (n : ℕ) : Bool :=
  traceThirdGuard n && (decide (n ≤ 2) ||
    decide (traceFast (traceSplitSeed n 2 : ZMod n) (n-1) = 2))

theorem traceFourierGuard_prime {n : ℕ} (hp : n.Prime) : traceFourierGuard n = true := by
  haveI : Fact n.Prime := ⟨hp⟩
  rw [traceFourierGuard, traceThirdGuard_prime hp, Bool.true_and, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  by_cases h : n ≤ 2
  · exact .inl h
  have h2 : 2 < n := by omega
  have hne : (2 : ZMod n) ≠ 0 := by
    have h' := (ZMod.natCast_eq_zero_iff 2 n).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h2)
    simpa using h'
  exact Or.inr ((traceSplit_return (by decide : 0 < 2) h2 _).mpr
    (by simpa using ZMod.pow_card_sub_one_eq_one hne))

/-- At most L−1 split rounds use three ladders each. The two guard
ladders fit within the same 6L⁴ reserve. -/
theorem traceGuardSplit_budget (n : ℕ) :
    (2 + 3 * (aksBits n - 1)) * (2 * n.log2 + 1) * aksBits n^2 ≤ 6 * aksBits n^4 := by
  have h1 : 2 + 3 * (aksBits n - 1) ≤ 3 * aksBits n := by unfold aksBits; omega
  have h2 : 2 * n.log2 + 1 ≤ 2 * aksBits n := by unfold aksBits; omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)).trans (le_of_eq (by ring))

def traceTreeAux : ℕ → ℕ → Option Bool × ℕ
  | 0, _ => (none, 0)
  | fuel+1, n =>
    if n < 5 then (some (decide (n=2 ∨ n=3)), 1)
    else if n%2 = 0 ∨ traceFourierGuard n = false then (some false, 8*aksBits n^4)
    else
      let s := traceSmallSplit n
      let m := s.1.prod
      let q := s.2
      if q = 1 then traceFullStep n s.1 0
      else match traceModeSplit n q with
        | none => traceOneStep n m q s.1 (traceTreeAux fuel q)
        | some (u,v) =>
          if n.sqrt < u then traceOneStep n (m*v) u [] (traceTreeAux fuel u)
          else if n.sqrt < v then traceOneStep n (m*u) v [] (traceTreeAux fuel v)
          else traceTwoStep n u v s.1 (traceTreeAux fuel u) (traceTreeAux fuel v)

theorem traceTreeAux_spec (fuel n : ℕ) : TraceNodeSpec n (traceTreeAux fuel n) := by
  induction fuel generalizing n with
  | zero => simp [TraceNodeSpec, traceTreeAux]
  | succ fuel ih =>
    have hone : 1 ≤ 800000 * aksBits n ^ 5 := by
      unfold aksBits
      exact Nat.succ_le_of_lt (by positivity)
    rw [traceTreeAux]
    split
    · next hn =>
      refine ⟨?_,hone⟩
      intro b h
      obtain rfl := Option.some.inj h
      interval_cases n <;> decide
    · next h5 =>
      have hn : 5 ≤ n := by omega
      split
      · next he =>
        have hc : ¬ n.Prime := by
          intro hp
          rcases he with h | h
          · have := hp.eq_two_or_odd
            omega
          · rw [traceFourierGuard_prime hp] at h
            contradiction
        exact ⟨by simp [hc], (Nat.le_add_right _ _).trans (traceTree_base n)⟩
      · next ho =>
        obtain ⟨hm,hq,_⟩ := trace_odd_split hn (fun h => ho (.inl h))
        obtain ⟨hf,hprod,_⟩ := traceSmallSplit_spec (by omega : 1 < n)
        unfold traceSmallFactors at hf hprod
        have hps := fun a ha => (hf a ha).1
        dsimp only
        split
        · next h =>
          rw [h, mul_one] at hprod
          exact traceFullStep_spec hn hprod hps (by simpa using traceTree_base n)
        · split
          · exact traceOneStep_spec hn hm hq hprod (fun _ => ⟨rfl,hps⟩) (ih _)
          · next u v hit =>
            obtain ⟨hu,hv,he⟩ := traceModeSplit_spec hit
            rw [← he] at hprod
            split
            · next h =>
              apply traceOneStep_spec hn (hm.trans (Nat.le_mul_of_pos_right _ (by omega)))
                (by omega) _ (by intro h'; omega) (ih _)
              rwa [mul_assoc, mul_comm v u]
            · next h =>
              split
              · next h' =>
                apply traceOneStep_spec hn (hm.trans (Nat.le_mul_of_pos_right _ (by omega)))
                  (by omega) _ (by intro h''; omega) (ih _)
                rwa [mul_assoc]
              · exact traceTwoStep_spec hn (by omega) (by omega) hprod hps (ih _) (ih _)

/-- Repeat the fresh-seed screen at every recursive node. -/
def traceFourier (n : ℕ) : Option Bool × ℕ := traceTreeAux (aksBits n) n

theorem traceFourier_sound {n : ℕ} {b : Bool} (h : (traceFourier n).1 = some b) :
    b = true ↔ n.Prime := (traceTreeAux_spec (aksBits n) n).1 b h

theorem traceFourier_work (n : ℕ) :
    (traceFourier n).2 ≤ 800000 * aksBits n ^ 5 := (traceTreeAux_spec (aksBits n) n).2

/-- Full coverage on the smooth-predecessor class, including composites. -/
theorem traceFourier_smooth {n : ℕ} (hn : 5 ≤ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n-1 → p ≤ aksBits n ^ 2) :
    (traceFourier n).1 = some (decide n.Prime) := by
  have hp := (traceSmallFactors_complete_iff (by omega : 1 < n)).mpr hs
  obtain ⟨_,he,_⟩ := traceSmallSplit_spec (by omega : 1 < n)
  rw [hp] at he
  have h1 : (traceSmallSplit n).2 = 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1) (by simpa using he)
  have hsome : ∃ b, (traceFourier n).1 = some b := by
    rw [traceFourier, aksBits, traceTreeAux, if_neg (by omega)]
    split
    · exact ⟨_,rfl⟩
    · dsimp only
      rw [if_pos h1]
      exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := hsome
  rw [hb, Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq]
  exact traceFourier_sound hb

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceGuardSplit_budget
#print axioms CompactDualSpectrum.traceTreeAux_spec
#print axioms CompactDualSpectrum.traceFourierGuard_prime
#print axioms CompactDualSpectrum.traceFourier_sound
#print axioms CompactDualSpectrum.traceFourier_work
#print axioms CompactDualSpectrum.traceFourier_smooth
