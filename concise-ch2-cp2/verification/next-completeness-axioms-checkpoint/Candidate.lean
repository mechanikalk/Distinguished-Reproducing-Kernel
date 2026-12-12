import Helpers

/-! Direct completeness for the exact inherited recognized trace fragment.
Truth is a hypothesis of this metatheorem, not a checker branch. The bounded
negated-existential semantics retain their classical double-negation boundary;
this theorem makes no extracted proof-search or empty-axiom promise. -/
namespace Concise.NextCompletenessAxiomsDraft
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker

/-- Closed order leaves are checked by the structural implementation. -/
theorem infer_closed_of_values (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n) (hle : n ≤ m) :
    ConstructiveTraceChecker.infer (.closedNotLess k a b) = some (.neg (lessAt k a b)) := by
  change (do
    let m ← closedValue a
    let n ← closedValue b
    if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = _
  rw [ha, hb]
  exact if_pos hle

theorem traceSupported_derivation (φ : NFormula) (hs : TraceSupported φ)
    (hclosed : formulaRegisters φ = ∅) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ := by
  suffices h : ∀ N φ, traceFormulaNodes φ = N → TraceSupported φ →
      formulaRegisters φ = ∅ → numberFormula ρ φ →
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ from
    h (traceFormulaNodes φ) φ rfl hs hclosed htrue
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro φ hn hs hc ht
    cases hs with
    | equal a b =>
      obtain ⟨ha, hb⟩ : termRegisters a = ∅ ∧ termRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      have va := closedValue_of_termRegisters_eq_empty ρ a ha
      have vb := closedValue_of_termRegisters_eq_empty ρ b hb
      change evalNumber ρ a = evalNumber ρ b at ht
      refine ⟨.base (.eq (.closed (a, b))), ?_⟩
      simp [ConstructiveTraceChecker.infer_base, inferNProofConstructive, inferAProofConstructive, checkClosedConstructive, OptionLeafCore.checkEq, OptionLeafCore.checkPair, va, vb, ht]
    | notEqual a b =>
      obtain ⟨ha, hb⟩ : termRegisters a = ∅ ∧ termRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      have va := closedValue_of_termRegisters_eq_empty ρ a ha
      have vb := closedValue_of_termRegisters_eq_empty ρ b hb
      change evalNumber ρ a ≠ evalNumber ρ b at ht
      refine ⟨.base (.neqClosed a b), ?_⟩
      simp [ConstructiveTraceChecker.infer_base, inferNProofConstructive, checkClosedNeConstructive, OptionLeafCore.checkNe, OptionLeafCore.checkPair, va, vb, ht]
    | notLess k a b ha hb =>
      obtain ⟨ca, cb⟩ := notLess_closed_parts k a b ha hb hc
      have va := closedValue_of_termRegisters_eq_empty ρ a ca
      have vb := closedValue_of_termRegisters_eq_empty ρ b cb
      have hle : evalNumber ρ b ≤ evalNumber ρ a := by
        have hnlt : ¬ evalNumber ρ a < evalNumber ρ b :=
          fun hlt => ht ((number_lessAt_closed ρ k a b _ _ va vb).2 hlt)
        omega
      exact ⟨.closedNotLess k a b, infer_closed_of_values k a b _ _ va vb hle⟩
    | @conj a b ha hb =>
      obtain ⟨ca, cb⟩ : formulaRegisters a = ∅ ∧ formulaRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      obtain ⟨pa, hpa⟩ := ih (traceFormulaNodes a) (by simp [traceFormulaNodes] at hn; omega)
        a rfl ha ca ht.1
      obtain ⟨pb, hpb⟩ := ih (traceFormulaNodes b) (by simp [traceFormulaNodes] at hn; omega)
        b rfl hb cb ht.2
      exact ⟨.conj pa pb, by simp [ConstructiveTraceChecker.infer_conj, hpa, hpb]⟩
    | @disj a b ha hb =>
      obtain ⟨ca, cb⟩ : formulaRegisters a = ∅ ∧ formulaRegisters b = ∅ := by
        simpa only [formulaRegisters, Finset.union_eq_empty] using hc
      cases ht with
      | inl ht =>
        obtain ⟨pa, hpa⟩ := ih (traceFormulaNodes a) (by simp [traceFormulaNodes] at hn; omega)
          a rfl ha ca ht
        exact ⟨.disjLeft pa b, by simp [ConstructiveTraceChecker.infer_left, hpa]⟩
      | inr ht =>
        obtain ⟨pb, hpb⟩ := ih (traceFormulaNodes b) (by simp [traceFormulaNodes] at hn; omega)
          b rfl hb cb ht
        exact ⟨.disjRight a pb, by simp [ConstructiveTraceChecker.infer_right, hpb]⟩
    | @existsReg i body hs =>
      obtain ⟨n, ht⟩ := ht
      have cs : formulaRegisters (substituteNFormula i n body) = ∅ := by
        rw [formulaRegisters_substituteNFormula]
        exact hc
      have ts : numberFormula ρ (substituteNFormula i n body) :=
        (ConstructiveSoundness.formula_substitution ρ i n body).2 ht
      obtain ⟨p, hp⟩ := ih (traceFormulaNodes (substituteNFormula i n body))
        (by rw [traceFormulaNodes_substitute]; simp [traceFormulaNodes] at hn; omega)
        _ rfl (traceSupported_substitute hs i n) cs ts
      exact ⟨.existsIntro i n body p, by simp [ConstructiveTraceChecker.infer_exists, hp]⟩
    | @bounded i k bound row hik hi hk hs =>
      obtain ⟨cb, cr⟩ := bounded_closed_parts i k bound row hi hk hc
      let B := evalNumber ρ bound
      have hb : closedValue bound = some B := closedValue_of_termRegisters_eq_empty ρ bound cb
      have hall := (number_boundedAt ρ i k bound row B hb hik).1 ht
      have hchildren : ∀ j, j < B + 1 → ∃ p : TraceProof,
          ConstructiveTraceChecker.infer p = some (substituteNFormula i j row) := by
        intro j hj
        have cs : formulaRegisters (substituteNFormula i j row) = ∅ := by
          rw [formulaRegisters_substituteNFormula]
          exact cr
        have ts : numberFormula ρ (substituteNFormula i j row) :=
          (ConstructiveSoundness.formula_substitution ρ i j row).2 (hall j (Nat.le_of_lt_succ hj))
        apply ih (traceFormulaNodes (substituteNFormula i j row))
          (by rw [traceFormulaNodes_substitute]; simp [boundedAt, lessAt, traceFormulaNodes] at hn; omega)
          _ rfl (traceSupported_substitute hs i j) cs ts
      obtain ⟨children, hlength, hchecked⟩ := children_from_derivations i row 0 (B+1)
        (by simpa only [Nat.zero_add] using hchildren)
      refine ⟨.bounded i k bound row children, ?_⟩
      rw [ConstructiveTraceChecker.infer_bounded, hb]
      change (if k ≠ i ∧ children.length = B+1 ∧
        ConstructiveTraceChecker.checkChildren i row 0 children = true then
        some (boundedAt i k bound row) else none) = _
      exact if_pos ⟨hik, hlength, hchecked⟩

/-- Exact old recognized language and hypotheses, with the actual structural
inference as conclusion. No old inference or completeness comparison is used. -/
theorem traceSupported_complete (φ : NFormula) (hclosed : formulaRegisters φ = ∅)
    (hsupported : traceSupported φ = true) (ρ : ℕ → ℕ) (htrue : numberFormula ρ φ) :
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ :=
  traceSupported_derivation φ (traceSupported_sound φ hsupported) hclosed ρ htrue

end Concise.NextCompletenessAxiomsDraft
