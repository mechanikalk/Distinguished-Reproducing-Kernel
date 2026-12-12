import NativeReplayFixed

/-! Minimal generating sets for forward derivation in the finite journal.
A closed set can contain unsupported initial facts. These omission tests
concern ordinary rule consequences, independently of exact support. -/
set_option genInjectivity false
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof

/-- All eleven deletion tests use the actual saturation algorithm. -/
theorem deletion_trials (s : Route) : (basis s).all (fun i =>
    decide (14 ∉ (saturate rules ((basis s).erase i)).1.2)) = true := by
  cases s <;> decide

theorem deletion_misses (s : Route) (i : Nat) (hi : i ∈ basis s) :
    14 ∉ (saturate rules ((basis s).erase i)).1.2 :=
  of_decide_eq_true (List.all_eq_true.mp (deletion_trials s) i hi)

/-- Multiplicities and order of the supplied facts do not matter. -/
theorem chart_reachable_iff (s : Route) (xs : List Nat) (sub : xs ⊆ basis s) :
    14 ∈ (saturate rules xs).1.2 ↔ basis s ⊆ xs := by
  rw [saturated_iff]
  constructor
  · intro h i hi
    by_cases hx : i ∈ xs
    · exact hx
    apply False.elim
    apply deletion_misses s i hi
    apply (saturated_iff _ _ _).mpr
    intro V hv hs
    apply h V hv
    intro j hj
    have hji : j ≠ i := fun he => hx (he ▸ hj)
    exact hs _ ((List.mem_erase_of_ne hji).mpr (sub hj))
  · intro h V hv hs
    exact (consequence s 14).mp (by decide) V hv (fun j hj => hs j (h hj))

/-- Any in-range request containing the chart has exactly the same criterion. -/
theorem proof_iff (s : Route) (xs goals : List Nat) (sub : xs ⊆ basis s)
    (hg : goals ⊆ allFacts) (h14 : 14 ∈ goals) :
    (∃ p, check rules (xs,goals) p=true) ↔ basis s ⊆ xs := by
  constructor
  · rintro ⟨p,hp⟩
    apply (chart_reachable_iff s xs sub).mp
    exact (saturated_iff _ _ _).mpr (fun V hv hs => sound hp V hv hs 14 h14)
  · intro h
    refine ⟨(saturate rules xs).2,(check_saturated_iff rules (xs,goals)).mpr ?_⟩
    intro V hv hs n hn
    exact (consequence s n).mp (List.mem_range.mp (hg hn)) V hv (fun j hj => hs j (h hj))

theorem chart_proof_iff (s : Route) (xs : List Nat) (sub : xs ⊆ basis s) :
    (∃ p, check rules (xs,[14]) p=true) ↔ basis s ⊆ xs :=
  proof_iff s xs [14] sub (by decide) (by decide)

theorem full_proof_iff (s : Route) (xs : List Nat) (sub : xs ⊆ basis s) :
    (∃ p, check rules (xs,allFacts) p=true) ↔ basis s ⊆ xs :=
  proof_iff s xs allFacts sub (fun _ hi => hi) (by decide)

/-- No proof length or restriction on the other requested outputs is needed. -/
theorem deletion_rejects (s : Route) (i : Nat) (hi : i ∈ basis s)
    (goals : List Nat) (h14 : 14 ∈ goals) (p : Proof) :
    check rules ((basis s).erase i,goals) p=false := by
  cases hp : check rules ((basis s).erase i,goals) p with
  | false => rfl
  | true =>
    exact False.elim (deletion_misses s i hi
      ((saturated_iff _ _ _).mpr (fun V hv hs => sound hp V hv hs 14 h14)))

#print axioms deletion_trials
#print axioms chart_reachable_iff
#print axioms chart_proof_iff
#print axioms full_proof_iff
#print axioms deletion_rejects
end Concise.NativeIncidenceDiagram.Journal
