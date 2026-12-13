import PrimeTraceDiscovery
import PrimeTraceSmooth

/-!
# Recursive discovery without a supplied factor list

Strip prime factors through the square of the input bit length from n−1.
If a cofactor survives, recurse once on that cofactor. Its primality
licenses adding it to the factor list. A composite or unresolved cofactor
leaves the original input unresolved. A negative answer at the current
level certifies compositeness of the current input.
-/

namespace CompactDualSpectrum

/-- Fuel counts levels, including the current one. -/
def traceCascadeAux : ℕ → ℕ → Option Bool
  | 0, _ => none
  | fuel + 1, n =>
    if n < 5 then some (decide (n = 2 ∨ n = 3))
    else
      let s := traceSmallSplit n
      if s.2 = 1 then some (traceDiscover n s.1)
      else if traceCascadeAux fuel s.2 = some true then some (traceDiscover n (s.2 :: s.1))
      else none

def traceCascade (n : ℕ) : Option Bool := traceCascadeAux (aksBits n) n

/-- The arithmetic condition on a chain of cofactors for the algorithm
to settle the original input within the specified number of levels. -/
def traceCascadePath : ℕ → ℕ → Prop
  | 0, _ => False
  | fuel + 1, n =>
    n < 5 ∨ (traceSmallSplit n).2 = 1 ∨
      (traceSmallSplit n).2.Prime ∧ traceCascadePath fuel (traceSmallSplit n).2

private theorem some_bool_iff {a b : Bool} {P : Prop} (h : a = true ↔ P) :
    some a = some b ↔ (b = true ↔ P) := by
  rw [← h]
  cases a <;> cases b <;> decide

theorem traceCascadeAux_iff {fuel n : ℕ} {b : Bool} :
    traceCascadeAux fuel n = some b ↔ traceCascadePath fuel n ∧ (b = true ↔ n.Prime) := by
  induction fuel generalizing n b with
  | zero => simp [traceCascadeAux, traceCascadePath]
  | succ fuel ih =>
    rw [traceCascadeAux, traceCascadePath]
    split
    · next hn =>
      have hs : decide (n = 2 ∨ n = 3) = true ↔ n.Prime := by interval_cases n <;> decide
      rw [some_bool_iff hs]
      simp [hn]
    · next hn =>
      have hn' : 5 ≤ n := le_of_not_gt hn
      obtain ⟨hf, he, _⟩ := traceSmallSplit_spec (by omega : 1 < n)
      unfold traceSmallFactors at hf he
      have hq := fun q hq => (hf q hq).1
      dsimp only
      split
      · next hu =>
        rw [hu, mul_one] at he
        rw [some_bool_iff (traceDiscover_iff hn' he hq)]
        simp [hn, hu]
      · next hu =>
        have hrec : traceCascadeAux fuel (traceSmallSplit n).2 = some true ↔
            (traceSmallSplit n).2.Prime ∧ traceCascadePath fuel (traceSmallSplit n).2 := by
          rw [ih]
          simp [and_comm]
        split
        · next hit =>
          have hctx := hrec.mp hit
          have hprod : ((traceSmallSplit n).2 :: (traceSmallSplit n).1).prod = n - 1 := by
            rw [List.prod_cons, mul_comm, he]
          have hh := traceDiscover_iff hn' hprod (List.forall_mem_cons.mpr ⟨hctx.1, hq⟩)
          rw [some_bool_iff hh]
          simp [hn, hu, hctx]
        · next hmiss =>
          have hctx := mt hrec.mpr hmiss
          simp [hn, hu, hctx]

theorem traceCascade_iff {n : ℕ} {b : Bool} :
    traceCascade n = some b ↔ traceCascadePath (aksBits n) n ∧ (b = true ↔ n.Prime) :=
  traceCascadeAux_iff

theorem traceCascade_sound {n : ℕ} {b : Bool} (h : traceCascade n = some b) :
    b = true ↔ n.Prime := (traceCascade_iff.mp h).2

theorem traceCascade_prime_iff {n : ℕ} (hp : n.Prime) :
    traceCascade n = some true ↔ traceCascadePath (aksBits n) n := by
  simp [traceCascade_iff, hp]

private theorem residue_one_of_smooth {n : ℕ} (hn : 1 < n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n - 1 → q ≤ aksBits n ^ 2) :
    (traceSmallSplit n).2 = 1 := by
  have he := (traceSmallSplit_spec hn).2.1
  rw [(traceSmallFactors_complete_iff hn).mpr hs] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hn) (he.trans (Nat.mul_one _).symm)

theorem traceCascade_smooth {n : ℕ} (hn : 1 < n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n - 1 → q ≤ aksBits n ^ 2) :
    traceCascade n = some (decide n.Prime) := by
  apply traceCascade_iff.mpr
  refine ⟨?_, by simp⟩
  rw [aksBits, traceCascadePath]
  exact Or.inr (Or.inl (residue_one_of_smooth hn hs))

theorem traceCascade_one_more {n : ℕ} (hn : 1 < n) (hp : (traceSmallSplit n).2.Prime)
    (hs : ∀ q : ℕ, q.Prime → q ∣ (traceSmallSplit n).2 - 1 →
      q ≤ aksBits (traceSmallSplit n).2 ^ 2) :
    traceCascade n = some (decide n.Prime) := by
  apply traceCascade_iff.mpr
  refine ⟨?_, by simp⟩
  rw [aksBits, traceCascadePath]
  refine Or.inr (Or.inr ⟨hp, ?_⟩)
  have hlog : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.log2 ≠ 0)
  rw [hfuel, traceCascadePath]
  exact Or.inr (Or.inl (residue_one_of_smooth hp.one_lt hs))

theorem traceCascade_miss {n : ℕ} (hn : 5 ≤ n) (hr : 1 < (traceSmallSplit n).2)
    (hc : ¬ (traceSmallSplit n).2.Prime) : traceCascade n = none := by
  cases h : traceCascade n with
  | none => rfl
  | some b =>
    have hpath := (traceCascade_iff.mp h).1
    rw [aksBits, traceCascadePath] at hpath
    simp [hn.not_gt, hr.ne', hc] at hpath

/-- A chain ending in a small input or full extraction, with every
nonterminal cofactor prime. No depth bound appears in this condition. -/
inductive TraceCascadeChain : ℕ → Prop
  | terminal {n : ℕ} (h : n < 5 ∨ (traceSmallSplit n).2 = 1) : TraceCascadeChain n
  | step {n : ℕ} (hp : (traceSmallSplit n).2.Prime) (tail : TraceCascadeChain (traceSmallSplit n).2) :
      TraceCascadeChain n

theorem traceCascadePath_chain {fuel n : ℕ} (h : traceCascadePath fuel n) :
    TraceCascadeChain n := by
  induction fuel generalizing n with
  | zero => exact False.elim h
  | succ fuel ih =>
    rw [traceCascadePath] at h
    rcases h with h | h | ⟨hp, ht⟩
    · exact .terminal (.inl h)
    · exact .terminal (.inr h)
    · exact .step hp (ih ht)

/-- On an odd prime input the predecessor loses at least its factor 2.
Thus a surviving prime cofactor has strictly fewer bits. -/
theorem traceCascade_bits_drop {n : ℕ} (hn : 5 ≤ n) (hp : n.Prime)
    (hr : (traceSmallSplit n).2.Prime) : aksBits (traceSmallSplit n).2 < aksBits n := by
  obtain ⟨_, he, hclean⟩ := traceSmallSplit_spec hp.one_lt
  have hlog : 1 ≤ n.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
  have hB : 2 ≤ aksBits n ^ 2 := by unfold aksBits; nlinarith
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hd : 2 ∣ (traceSmallFactors n).prod * (traceSmallSplit n).2 := by
    rw [he]
    omega
  have hfac := (Nat.prime_two.dvd_mul.mp hd).resolve_right (hclean 2 le_rfl hB)
  have hpos : 0 < (traceSmallFactors n).prod := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at he
    omega
  have htwo := Nat.le_of_dvd hpos hfac
  have hle : (traceSmallSplit n).2.log2 + 1 ≤ n.log2 := by
    apply (Nat.le_log2 hp.ne_zero).mpr
    rw [pow_succ']
    exact (Nat.mul_le_mul htwo (Nat.log2_self_le hr.ne_zero)).trans (he.le.trans (Nat.sub_le _ _))
  exact Nat.succ_le_succ hle

theorem TraceCascadeChain.path {n fuel : ℕ} (h : TraceCascadeChain n) (hp : n.Prime)
    (hf : aksBits n ≤ fuel) : traceCascadePath fuel n := by
  induction h generalizing fuel with
  | @terminal n ht =>
    cases fuel with
    | zero => unfold aksBits at hf; omega
    | succ fuel =>
      rw [traceCascadePath]
      exact ht.imp_right Or.inl
  | @step n hr _ ih =>
    cases fuel with
    | zero => unfold aksBits at hf; omega
    | succ fuel =>
      rw [traceCascadePath]
      by_cases hn : n < 5
      · exact .inl hn
      have hdrop := traceCascade_bits_drop (le_of_not_gt hn) hp hr
      exact .inr (.inr ⟨hr, ih hr (by omega)⟩)

theorem traceCascade_prime_chain_iff {n : ℕ} (hp : n.Prime) :
    traceCascade n = some true ↔ TraceCascadeChain n :=
  (traceCascade_prime_iff hp).trans ⟨traceCascadePath_chain, fun h => h.path hp le_rfl⟩

/- These small fixtures use independent trial division through the square root
to establish primality of each integer in the example. -/
section Examples

set_option maxRecDepth 4000

private theorem cascade_fixture_prime {n : ℕ} (hn : 2 ≤ n)
    (h : (List.range (n.sqrt + 1)).all (fun q => decide (2 ≤ q → ¬ q ∣ n)) = true) :
    n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro q hq hle
  exact of_decide_eq_true (List.all_eq_true.mp h q (List.mem_range.mpr (by omega))) hq

/-- Both prime factors of the remaining cofactor exceed the trial bound 324. -/
theorem traceCascade_prime_miss :
    Nat.Prime 233687 ∧ (traceSmallSplit 233687).2 = 331 * 353 ∧ traceCascade 233687 = none := by
  have hr : (traceSmallSplit 233687).2 = 331 * 353 := by decide +kernel
  refine ⟨cascade_fixture_prime (by decide) (by decide +kernel), hr,
    traceCascade_miss (by decide) ?_ ?_⟩
  · rw [hr]
    decide
  · rw [hr]
    exact Nat.not_prime_mul (by decide) (by decide)

private theorem cascade_fixture_step {n : ℕ} (m : ℕ) (h : (traceSmallSplit n).2 = m)
    (hm : 2 ≤ m)
    (hp : (List.range (m.sqrt + 1)).all (fun q => decide (2 ≤ q → ¬ q ∣ m)) = true)
    (tail : TraceCascadeChain m) : TraceCascadeChain n :=
  .step (h.symm ▸ cascade_fixture_prime hm hp) (h.symm ▸ tail)

/-- Seven recursive cofactor steps precede full extraction at 89. -/
theorem traceCascade_long_chain : traceCascade 138197 = some true := by
  apply (traceCascade_prime_chain_iff (cascade_fixture_prime (by decide) (by decide +kernel))).mpr
  refine cascade_fixture_step 34549 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine cascade_fixture_step 2879 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine cascade_fixture_step 1439 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine cascade_fixture_step 719 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine cascade_fixture_step 359 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine cascade_fixture_step 179 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine cascade_fixture_step 89 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact .terminal (.inr (by decide +kernel))

end Examples

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceCascade_iff
#print axioms CompactDualSpectrum.traceCascade_sound
#print axioms CompactDualSpectrum.traceCascade_prime_iff
#print axioms CompactDualSpectrum.traceCascade_smooth
#print axioms CompactDualSpectrum.traceCascade_one_more
#print axioms CompactDualSpectrum.traceCascade_miss
#print axioms CompactDualSpectrum.traceCascade_bits_drop
#print axioms CompactDualSpectrum.traceCascade_prime_chain_iff
#print axioms CompactDualSpectrum.traceCascade_prime_miss
#print axioms CompactDualSpectrum.traceCascade_long_chain
