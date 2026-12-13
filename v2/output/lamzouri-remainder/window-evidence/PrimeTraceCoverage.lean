import PrimeTraceTree

/-!
# Which inputs does the bounded test settle?

The predicate below describes the arithmetic needed by the recursion
without referring to the witness search. A remaining cofactor may be
prime, or a mode can split it and give smaller problems. Only the larger
child is needed if it exceeds √n. For prime inputs this gives an exact
criterion for success. A concrete miss prevents treating none as false.
-/

namespace CompactDualSpectrum

def TraceReady : ℕ → ℕ → Prop
  | 0, _ => False
  | fuel+1, n =>
    if n < 5 then True
    else if n%2 = 0 ∨ traceFourierGuard n = false then True
    else
      let r := (traceSmallSplit n).2
      let valid := fun q : ℕ => Nat.Prime q ∧ TraceReady fuel q
      if r = 1 then True
      else match traceModeSplit n r with
        | none => valid r
        | some (u,v) =>
          if n.sqrt < u then valid u
          else if n.sqrt < v then valid v
          else valid u ∧ valid v

private theorem full_some (n : ℕ) (qs : List ℕ) (prior : ℕ) :
    ∃ b, (traceFullStep n qs prior).1 = some b := ⟨_,rfl⟩

private theorem one_some (n m q : ℕ) (qs : List ℕ) (w : Option Bool × ℕ) :
    (∃ b, (traceOneStep n m q qs w).1 = some b) ↔ w.1 = some true := by
  rw [traceOneStep]
  split <;> simp_all

private theorem two_some (n u v : ℕ) (qs : List ℕ) (x y : Option Bool × ℕ) :
    (∃ b, (traceTwoStep n u v qs x y).1 = some b) ↔ x.1 = some true ∧ y.1 = some true := by
  rw [traceTwoStep]
  split
  · next h => exact iff_of_true (full_some ..) h
  · next h => simp [h]

theorem traceTree_coverage (fuel n : ℕ) :
    (∃ b, (traceTreeAux fuel n).1 = some b) ↔ TraceReady fuel n := by
  induction fuel generalizing n with
  | zero => simp [traceTreeAux, TraceReady]
  | succ fuel ih =>
    have key (a : ℕ) : (traceTreeAux fuel a).1 = some true ↔ a.Prime ∧ TraceReady fuel a := by
      constructor
      · intro h
        exact ⟨((traceTreeAux_spec fuel a).1 _ h).mp rfl, (ih a).mp ⟨_,h⟩⟩
      · rintro ⟨hp,hr⟩
        obtain ⟨b,hb⟩ := (ih a).mpr hr
        exact hb.trans (congrArg some (((traceTreeAux_spec fuel a).1 b hb).mpr hp))
    rw [traceTreeAux, TraceReady]
    split
    · simp
    split
    · simp
    dsimp only
    split
    · exact iff_of_true (full_some ..) trivial
    cases hm : traceModeSplit n (traceSmallSplit n).2 with
    | none => simp only [one_some, key]
    | some pair =>
      obtain ⟨u,v⟩ := pair
      by_cases hu : n.sqrt < u
      · simp only [if_pos hu, one_some, key]
      by_cases hv : n.sqrt < v
      · simp only [if_neg hu, if_pos hv, one_some, key]
      · simp only [if_neg hu, if_neg hv, two_some, key]

/-- This is an exact arithmetic characterization, valid for primes
and composites, of when the procedure returns a decision. -/
theorem traceFourier_coverage (n : ℕ) :
    (∃ b, (traceFourier n).1 = some b) ↔
      TraceReady (aksBits n) n := traceTree_coverage _ _

theorem traceFourier_prime_iff {n : ℕ} (hp : n.Prime) :
    (traceFourier n).1 = some true ↔ TraceReady (aksBits n) n := by
  have h := traceFourier_coverage n
  constructor
  · intro ha
    exact h.mp ⟨_,ha⟩
  · intro ha
    obtain ⟨b,hb⟩ := h.mpr ha
    exact hb.trans (congrArg some ((traceFourier_sound hb).mpr hp))

private theorem fixture_prime {n : ℕ} (hn : 2 ≤ n)
    (h : (List.range (n.sqrt + 1)).all (fun q => decide (2 ≤ q → ¬ q ∣ n)) = true) :
    n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro q hq hle
  exact of_decide_eq_true (List.all_eq_true.mp h q (List.mem_range.mpr (by omega))) hq

set_option maxRecDepth 4096 in
theorem traceFourier_miss :
    Nat.Prime 254699 ∧ (traceSmallSplit 254699).2 = 347 * 367 ∧
      traceModeSplit 254699 127349 = none ∧ (traceFourier 254699).1 = none := by
  have hp : Nat.Prime 254699 := fixture_prime (by decide) (by decide +kernel)
  have hr : (traceSmallSplit 254699).2 = 127349 := by decide +kernel
  have hs := traceModeSplit_examples.2.2.2.1
  have hc : ¬ Nat.Prime 127349 := Nat.not_prime_mul (a := 347) (b := 367) (by decide) (by decide)
  have hn : ¬ TraceReady (aksBits 254699) 254699 := by
    rw [aksBits, TraceReady, if_neg (by decide), traceFourierGuard_prime hp, if_neg (by decide)]
    simp only [hr, hs, if_neg (by decide : ¬ (127349 : ℕ) = 1)]
    exact fun h => hc h.1
  refine ⟨hp,hr,hs,?_⟩
  cases he : (traceFourier 254699).1 with
  | none => rfl
  | some b =>
    have h := (traceFourier_coverage _).mp ⟨_,he⟩
    exact (hn h).elim

/-- The same prime succeeds once the two missing factors are supplied. -/
theorem traceFourier_repaired :
    traceDiscover 254699 [2,347,367] = true := by
  refine (traceDiscover_iff (by decide) (by decide) ?_).mpr traceFourier_miss.1
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceTree_coverage
#print axioms CompactDualSpectrum.traceFourier_coverage
#print axioms CompactDualSpectrum.traceFourier_prime_iff
#print axioms CompactDualSpectrum.traceFourier_miss
#print axioms CompactDualSpectrum.traceFourier_repaired
