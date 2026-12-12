import Concise.ConstructiveCompleteness
namespace Concise.NextCompletenessAxiomsDraft
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations

/-- The exact finite witness assembly statement, proved by equality transport
rather than simplification under a function. No search/extraction is asserted. -/
theorem children_from_derivations (i : Nat) (row : NFormula) (start count : Nat)
    (h : ∀ j, j < count → ∃ p : TraceProof,
      ConstructiveTraceChecker.infer p = some (substituteNFormula i (start+j) row)) :
    ∃ ps : List TraceProof, ps.length = count ∧
      ConstructiveTraceChecker.checkChildren i row start ps = true := by
  induction count generalizing start with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ count ih =>
    obtain ⟨p, hp⟩ := h 0 (Nat.zero_lt_succ count)
    have tail : ∀ j, j < count → ∃ p : TraceProof,
        ConstructiveTraceChecker.infer p = some (substituteNFormula i ((start+1)+j) row) := by
      intro j hj
      obtain ⟨q, hq⟩ := h (j+1) (Nat.succ_lt_succ hj)
      have e : start+(j+1) = (start+1)+j :=
        (congrArg (fun n => start+n) (Nat.add_comm j 1)).trans (Nat.add_assoc start 1 j).symm
      exact ⟨q, e ▸ hq⟩
    obtain ⟨ps, hlen, hps⟩ := ih (start+1) tail
    refine ⟨p::ps, congrArg Nat.succ hlen, ?_⟩
    have hp' : ConstructiveTraceChecker.infer p = some (substituteNFormula i start row) := hp
    have hd : decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) = true :=
      decide_eq_true hp'
    change (decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) &&
      ConstructiveTraceChecker.checkChildren i row (start+1) ps) = true
    exact (congrArg (fun v => v && ConstructiveTraceChecker.checkChildren i row (start+1) ps) hd).trans hps

/-- Closure of the literal order syntax, using membership implications rather
than generic erase/insert simplification. -/
theorem notLess_closed_parts (k : Nat) (a b : ATerm)
    (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b)
    (hc : formulaRegisters (.neg (lessAt k a b)) = ∅) :
    termRegisters a = ∅ ∧ termRegisters b = ∅ := by
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hk : x ≠ k := fun h => ha (h ▸ hx)
    have hm : x ∈ formulaRegisters (.neg (lessAt k a b)) :=
      Finset.mem_erase.mpr ⟨hk, Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))))⟩
    exact Finset.notMem_empty x (hc ▸ hm)
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hk : x ≠ k := fun h => hb (h ▸ hx)
    have hm : x ∈ formulaRegisters (.neg (lessAt k a b)) :=
      Finset.mem_erase.mpr ⟨hk, Finset.mem_union.mpr (Or.inr hx)⟩
    exact Finset.notMem_empty x (hc ▸ hm)

/-- Exact bounded-syntax closure, with the same source binder guards. -/
theorem bounded_closed_parts (i k : Nat) (bound : ATerm) (row : NFormula)
    (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound)
    (hc : formulaRegisters (boundedAt i k bound row) = ∅) :
    termRegisters bound = ∅ ∧ (formulaRegisters row).erase i = ∅ := by
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hxi : x ≠ i := fun h => hi (h ▸ hx)
    have hxk : x ≠ k := fun h => hk (h ▸ hx)
    have hm : x ∈ formulaRegisters (boundedAt i k bound row) :=
      Finset.mem_erase.mpr ⟨hxi, Finset.mem_union.mpr (Or.inl
        (Finset.mem_erase.mpr ⟨hxk, Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))))⟩))⟩
    exact Finset.notMem_empty x (hc ▸ hm)
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have h := Finset.mem_erase.mp hx
    have hm : x ∈ formulaRegisters (boundedAt i k bound row) :=
      Finset.mem_erase.mpr ⟨h.1, Finset.mem_union.mpr (Or.inr h.2)⟩
    exact Finset.notMem_empty x (hc ▸ hm)
end Concise.NextCompletenessAxiomsDraft
