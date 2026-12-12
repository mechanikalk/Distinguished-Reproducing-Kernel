import Drk.Papers.Logicality.TraceProofRows
import Drk.Papers.Logicality.TraceProofCanonical

/-! One fixed arithmetic formula for the existing TraceProof code checker.
Zero rows may be skipped; positive roots and child rows certify actual inference.
The bounded rule reconstructs the exact finite child list from its arithmetic
chain. All graph statements apply to arbitrary raw input and conclusion codes. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

theorem traceProofRuleFormula_checked (ρ : ℕ → ℕ)
    (h : numberFormula ρ traceProofRuleFormula)
    (ih : ∀ c, c < ρ 0 → ∀ f, Nat.beta (ρ 15) c = f + 1 →
      checkTraceProofCode c f = true) :
    checkTraceProofCode (ρ 0) (ρ 1) = true := by
  simp only [traceProofRuleFormula, numberFormula] at h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨hp, hc⟩ := (number_traceProofBaseRow ρ).1 h
    obtain ⟨p, hpc⟩ := encodeNProof_surjective (ρ 2)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 1)
    have hip := (checkNProof_encode p φ).1 (by simpa only [hpc, hfc] using hc)
    have hp' : ρ 0 = encodeTraceProof (.base p) := by simpa only [encodeTraceProof, hpc] using hp
    rw [hp', ← hfc, checkTraceProofCode_encode]
    simpa only [inferTraceProof_base] using hip
  · obtain ⟨he, hpair, hp, hf, hform, hl, hr, hpl, hpr, hle⟩ :=
      (number_traceProofNotLessRow ρ).1 h
    obtain ⟨a, ha⟩ := encodeATerm_surjective (ρ 10)
    obtain ⟨b, hb⟩ := encodeATerm_surjective (ρ 11)
    rw [← ha, closedEvaluationCode_encode] at hl
    rw [← hb, closedEvaluationCode_encode] at hr
    cases hca : closedValue a with
    | none => simp only [hca, closedResultCode] at hl; omega
    | some x =>
      cases hcb : closedValue b with
      | none => simp only [hcb, closedResultCode] at hr; omega
      | some y =>
        have hyx : y ≤ x := by
          simp only [hca, hcb, closedResultCode] at hl hr
          omega
        have hp' : ρ 0 = encodeTraceProof (.closedNotLess (ρ 4) a b) := by
          simpa only [encodeTraceProof, encodeEquation, ha, hb, ← he, ← hpair] using hp
        have hf' : ρ 1 = encodeNFormula (.neg (lessAt (ρ 4) a b)) := by
          simpa only [encodeNFormula, encodeNFormula_lessAt, ha, hb, ← hform] using hf
        rw [hp', hf', checkTraceProofCode_encode]
        exact inferTraceProof_closedNotLess _ _ _ _ _ hca hcb hyx
  · obtain ⟨hpair, hp, hforms, hf, hl, hr⟩ := (number_nProofConjRow ρ).1 h
    have hll := Nat.left_le_pair (ρ 2) (ρ 4)
    have hrr := Nat.right_le_pair (ρ 2) (ρ 4)
    have hcl := ih (ρ 2) (by omega) (ρ 3) hl
    have hcr := ih (ρ 4) (by omega) (ρ 5) hr
    obtain ⟨p, hpc⟩ := encodeTraceProof_surjective (ρ 2)
    obtain ⟨q, hqc⟩ := encodeTraceProof_surjective (ρ 4)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    obtain ⟨ψ, hgc⟩ := encodeNFormula_surjective (ρ 5)
    have hip := (checkTraceProofCode_encode p φ).1 (by simpa only [hpc, hfc] using hcl)
    have hiq := (checkTraceProofCode_encode q ψ).1 (by simpa only [hqc, hgc] using hcr)
    have hp' : ρ 0 = encodeTraceProof (.conj p q) := by simp only [encodeTraceProof, hpc, hqc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.conj φ ψ) := by simp only [encodeNFormula, hfc, hgc, ← hforms, hf]
    rw [hp', hf', checkTraceProofCode_encode]
    simp [inferTraceProof, hip, hiq]
  · obtain ⟨hpair, hp, hforms, hf, hl⟩ := (number_nProofDisjLeftRow ρ).1 h
    have hll := Nat.left_le_pair (ρ 2) (ρ 5)
    have hc := ih (ρ 2) (by omega) (ρ 3) hl
    obtain ⟨p, hpc⟩ := encodeTraceProof_surjective (ρ 2)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    obtain ⟨ψ, hgc⟩ := encodeNFormula_surjective (ρ 5)
    have hip := (checkTraceProofCode_encode p φ).1 (by simpa only [hpc, hfc] using hc)
    have hp' : ρ 0 = encodeTraceProof (.disjLeft p ψ) := by simp only [encodeTraceProof, hpc, hgc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.disj φ ψ) := by simp only [encodeNFormula, hfc, hgc, ← hforms, hf]
    rw [hp', hf', checkTraceProofCode_encode]
    simp [inferTraceProof, hip]
  · obtain ⟨hpair, hp, hforms, hf, hr⟩ := (number_nProofDisjRightRow ρ).1 h
    have hrr := Nat.right_le_pair (ρ 3) (ρ 4)
    have hc := ih (ρ 4) (by omega) (ρ 5) hr
    obtain ⟨q, hqc⟩ := encodeTraceProof_surjective (ρ 4)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    obtain ⟨ψ, hgc⟩ := encodeNFormula_surjective (ρ 5)
    have hiq := (checkTraceProofCode_encode q ψ).1 (by simpa only [hqc, hgc] using hc)
    have hp' : ρ 0 = encodeTraceProof (.disjRight φ q) := by simp only [encodeTraceProof, hfc, hqc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.disj φ ψ) := by simp only [encodeNFormula, hfc, hgc, ← hforms, hf]
    rw [hp', hf', checkTraceProofCode_encode]
    simp [inferTraceProof, hiq]
  · obtain ⟨hpair, hpair', hpair'', hp, hform, hf, hl, hsub⟩ := (number_nProofExistsRow ρ).1 h
    have hrr := Nat.right_le_pair (ρ 6) (ρ 2)
    have hrr' := Nat.right_le_pair (ρ 5) (ρ 7)
    have hrr'' := Nat.right_le_pair (ρ 4) (ρ 8)
    have hc := ih (ρ 2) (by omega) (ρ 3) hl
    obtain ⟨p, hpc⟩ := encodeTraceProof_surjective (ρ 2)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 6)
    have hsub' : ρ 3 = encodeNFormula (substituteNFormula (ρ 4) (ρ 5) φ) := by
      simpa only [← hfc, formulaSubstitutionValue_encode] using hsub
    have hip := (checkTraceProofCode_encode p (substituteNFormula (ρ 4) (ρ 5) φ)).1
      (by simpa only [hpc, ← hsub'] using hc)
    have hp' : ρ 0 = encodeTraceProof (.existsIntro (ρ 4) (ρ 5) φ p) := by
      simp only [encodeTraceProof, hfc, hpc, ← hpair, ← hpair', ← hpair'', hp]
    have hf' : ρ 1 = encodeNFormula (.existsReg (ρ 4) φ) := by
      simp only [encodeNFormula, hfc, ← hform, hf]
    rw [hp', hf', checkTraceProofCode_encode]
    simp [inferTraceProof, hip]
  · obtain ⟨hpair, hpair', hpair'', hpair3, hp, hk, hv, hB, hf, hstart, hend, hsteps⟩ :=
      (number_traceProofBoundRow ρ).1 h
    obtain ⟨bound, hbcode⟩ := encodeATerm_surjective (ρ 4)
    obtain ⟨row, hrcode⟩ := encodeNFormula_surjective (ρ 5)
    have hb : closedValue bound = some (ρ 8) := by
      rw [← hbcode, closedEvaluationCode_encode] at hv
      cases hvalue : closedValue bound with
      | none => simp only [hvalue, closedResultCode] at hv; omega
      | some B =>
        simp only [hvalue, closedResultCode] at hv
        have : B = ρ 8 := by omega
        simp only [this]
    have hlistlt : ρ 6 < ρ 0 := by
      have := Nat.right_le_pair (ρ 5) (ρ 6)
      have := Nat.right_le_pair (ρ 4) (ρ 10)
      have := Nat.right_le_pair (ρ 3) (ρ 11)
      have := Nat.right_le_pair (ρ 2) (ρ 12)
      omega
    have hchain : TraceChildrenChain (ρ 15) (ρ 7) (ρ 6) (ρ 2)
        (encodeNFormula row) (ρ 8 + 1) := by
      refine ⟨hstart, hend, ?_⟩
      intro j hj
      simpa only [hrcode] using hsteps j (by omega)
    obtain ⟨children, hchildren, hlength, hchecked⟩ :=
      traceChildrenChain_sound (ρ 15) (ρ 7) (ρ 6) (ρ 2) row (ρ 8 + 1) hchain (by
        intro head hhead f hvalue
        exact ih head (lt_trans hhead hlistlt) f hvalue)
    have hp' : ρ 0 = encodeTraceProof (.bounded (ρ 2) (ρ 3) bound row children) := by
      simpa only [encodeTraceProof, hbcode, hrcode, hchildren, ← hpair, ← hpair',
        ← hpair'', ← hpair3] using hp
    have hf' : ρ 1 = encodeNFormula (boundedAt (ρ 2) (ρ 3) bound row) := by
      simpa only [encodeNFormula_boundedAt, hbcode, hrcode] using hf
    rw [hp', hf', checkTraceProofCode_encode]
    simp [inferTraceProof, hb, hk, hlength, hchecked]

/-- A row is skipped or carries a positive, fully checked local derivation.
Only registers 15 (table) and 16 (row index) are free. -/
def uniformTraceProofRowFormula : NFormula :=
  .disj (betaFormula (.ref 15) (.ref 16) (.lit 0))
    (existsBelow 15 (.conj (.equal (.ref 0) (.ref 16))
      (.conj (betaFormula (.ref 15) (.ref 0) (.plus (.ref 1) (.lit 1))) traceProofRuleFormula)))

/-- One fixed formula for every proof/conclusion code, with a bounded universal
expanded using negation and existence. Its only free inputs are registers 0/1. -/
def uniformTraceProofFormula : NFormula :=
  .existsReg 15 (.conj (betaFormula (.ref 15) (.ref 0) (.plus (.ref 1) (.lit 1)))
    (.neg (.existsReg 16 (.conj (.neg (lessFormula (.ref 0) (.ref 16)))
      (.neg uniformTraceProofRowFormula)))))

/-- The expanded bounded table condition, retaining the original environment
only to state the literal binder interpretation. It is not a formula atom. -/
def UniformTraceProofTable (ρ : ℕ → ℕ) (table bound : ℕ) : Prop :=
  ∀ code, code ≤ bound → numberFormula
    (Function.update (Function.update ρ 15 table) 16 code) uniformTraceProofRowFormula

theorem number_uniformTraceProofFormula_table (ρ : ℕ → ℕ) :
    numberFormula ρ uniformTraceProofFormula ↔
      ∃ table, ρ 1 + 1 = Nat.beta table (ρ 0) ∧ UniformTraceProofTable ρ table (ρ 0) := by
  simp only [uniformTraceProofFormula, numberFormula, number_betaFormula,
    number_lessFormula, evalNumber, Function.update_apply]
  simp only [show (0 : ℕ) ≠ 15 by decide, show (1 : ℕ) ≠ 15 by decide,
    show (0 : ℕ) ≠ 16 by decide, if_false, if_true, not_exists, not_and, not_not]
  simp only [UniformTraceProofTable, Nat.not_lt]

/-- A positive entry in any table satisfying the expanded rows is accepted by
the quantified checker. Soundness is proved by strict induction on the proof code;
skipped zero rows can never be used as a child or root. -/
theorem uniformTraceProofTable_checked (ρ : ℕ → ℕ) (table bound : ℕ)
    (ht : UniformTraceProofTable ρ table bound) (code : ℕ) (hc : code ≤ bound)
    (e : ℕ) (he : Nat.beta table code = e + 1) :
    checkTraceProofCode code e = true := by
  induction code using Nat.strong_induction_on generalizing e with
  | h code ih =>
    have hrow := ht code hc
    simp only [uniformTraceProofRowFormula, numberFormula, number_betaFormula,
      evalNumber, Function.update_apply] at hrow
    simp only [show (15 : ℕ) ≠ 16 by decide, if_false, if_true] at hrow
    rcases hrow with hzero | hrow
    · omega
    · obtain ⟨σ, hσ, hbody⟩ := (number_existsBelow _ 15 _).1 hrow
      have hs15 : σ 15 = table := by
        simpa only [Function.update_apply, show (15 : ℕ) ≠ 16 by decide,
          if_false, if_true] using hσ 15 le_rfl
      have hs16 : σ 16 = code := by
        simpa only [Function.update_self] using hσ 16 (by decide)
      simp only [numberFormula, number_betaFormula, evalNumber] at hbody
      have hs0 : σ 0 = code := hbody.1.trans hs16
      have hvalue : σ 1 + 1 = Nat.beta table code := by
        simpa only [hs15, hs0] using hbody.2.1
      have hs1 : σ 1 = e := by omega
      rw [← hs0, ← hs1]
      apply traceProofRuleFormula_checked σ hbody.2.2
      intro c hlt f hf
      have hlt' : c < code := by simpa only [hs0] using hlt
      apply ih c hlt' (by omega) f
      simpa only [hs15] using hf

/-- Uniform arithmetic proof-graph soundness on arbitrary raw codes. -/
theorem uniformTraceProofFormula_sound (ρ : ℕ → ℕ)
    (h : numberFormula ρ uniformTraceProofFormula) :
    checkTraceProofCode (ρ 0) (ρ 1) = true := by
  obtain ⟨table, he, ht⟩ := (number_uniformTraceProofFormula_table ρ).1 h
  exact uniformTraceProofTable_checked ρ table (ρ 0) ht (ρ 0) le_rfl (ρ 1) he.symm

set_option maxHeartbeats 800000 in
/-- Actual accepted TraceProof syntax supplies all witnesses for its arithmetic
rule. Every referenced child is strictly smaller than the parent code. -/
theorem traceProofRuleFormula_complete (ρ : ℕ → ℕ) (p : TraceProof) (φ : NFormula)
    (h : inferTraceProof p = some φ)
    (hchild : ∀ q ψ, encodeTraceProof q < encodeTraceProof p → inferTraceProof q = some ψ →
      Nat.beta (ρ 15) (encodeTraceProof q) = encodeNFormula ψ + 1) :
    ∃ σ, (∀ i, 15 ≤ i → σ i = ρ i) ∧ σ 0 = encodeTraceProof p ∧
      σ 1 = encodeNFormula φ ∧ numberFormula σ traceProofRuleFormula := by
  cases p with
  | base p =>
    have hp : inferNProof p = some φ := by simpa only [inferTraceProof_base] using h
    let σ := proofRowEnvironment ρ ![encodeTraceProof (.base p), encodeNFormula φ,
      encodeNProof p, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inl ?_⟩
    exact (number_traceProofBaseRow σ).2 ⟨by change encodeTraceProof (.base p) = _; rw [encodeTraceProof]; rfl,
      (checkNProof_encode p φ).2 hp⟩
  | closedNotLess k a b =>
    cases ha : closedValue a with
    | none => simp [inferTraceProof, ha] at h
    | some x =>
      cases hb : closedValue b with
      | none => simp [inferTraceProof, ha, hb] at h
      | some y =>
        by_cases hyx : y ≤ x
        · have he : NFormula.neg (lessAt k a b) = φ := by
            simpa [inferTraceProof, ha, hb, hyx] using h
          subst φ
          let σ := proofRowEnvironment ρ ![encodeTraceProof (.closedNotLess k a b),
            encodeNFormula (.neg (lessAt k a b)), 0, encodeEquation (a, b), k, 0, 0,
            Nat.pair k (encodeEquation (a, b)), 0, lessAtCode k (encodeATerm a) (encodeATerm b),
            encodeATerm a, encodeATerm b, x + 1, y + 1, 0]
          refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inl ?_)⟩
          apply (number_traceProofNotLessRow σ).2
          refine ⟨rfl, rfl, by change encodeTraceProof (.closedNotLess k a b) = _; rw [encodeTraceProof]; rfl,
            rfl, rfl, ?_, ?_, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_⟩
          · change x + 1 = closedEvaluationCode (encodeATerm a)
            rw [closedEvaluationCode_encode, ha]; rfl
          · change y + 1 = closedEvaluationCode (encodeATerm b)
            rw [closedEvaluationCode_encode, hb]; rfl
          · change ¬ x + 1 < y + 1
            omega
        · simp [inferTraceProof, ha, hb, hyx] at h
  | conj p q =>
    cases hp : inferTraceProof p with
    | none => simp [inferTraceProof, hp] at h
    | some ψ =>
      cases hq : inferTraceProof q with
      | none => simp [inferTraceProof, hp, hq] at h
      | some χ =>
        have he : NFormula.conj ψ χ = φ := by simpa [inferTraceProof, hp, hq] using h
        subst φ
        let σ := proofRowEnvironment ρ ![encodeTraceProof (.conj p q), encodeNFormula (.conj ψ χ), encodeTraceProof p, encodeNFormula ψ, encodeTraceProof q, encodeNFormula χ, 0, Nat.pair (encodeTraceProof p) (encodeTraceProof q), Nat.pair (encodeNFormula ψ) (encodeNFormula χ), 0, 0, 0, 0, 0, 0]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inl ?_))⟩
        apply (number_nProofConjRow σ).2
        refine ⟨rfl, by change encodeTraceProof (.conj p q) = _; rw [encodeTraceProof]; rfl,
          rfl, rfl, ?_, ?_⟩
        · change Nat.beta (ρ 15) (encodeTraceProof p) = encodeNFormula ψ + 1
          apply hchild p ψ _ hp
          have := Nat.left_le_pair (encodeTraceProof p) (encodeTraceProof q)
          simp only [encodeTraceProof]
          omega
        · change Nat.beta (ρ 15) (encodeTraceProof q) = encodeNFormula χ + 1
          apply hchild q χ _ hq
          have := Nat.right_le_pair (encodeTraceProof p) (encodeTraceProof q)
          simp only [encodeTraceProof]
          omega
  | disjLeft p χ =>
    cases hp : inferTraceProof p with
    | none => simp [inferTraceProof, hp] at h
    | some ψ =>
      have he : NFormula.disj ψ χ = φ := by simpa [inferTraceProof, hp] using h
      subst φ
      let σ := proofRowEnvironment ρ ![encodeTraceProof (.disjLeft p χ), encodeNFormula (.disj ψ χ), encodeTraceProof p, encodeNFormula ψ, 0, encodeNFormula χ, 0, Nat.pair (encodeTraceProof p) (encodeNFormula χ), Nat.pair (encodeNFormula ψ) (encodeNFormula χ), 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      apply (number_nProofDisjLeftRow σ).2
      refine ⟨rfl, by change encodeTraceProof (.disjLeft p χ) = _; rw [encodeTraceProof]; rfl,
        rfl, rfl, ?_⟩
      · change Nat.beta (ρ 15) (encodeTraceProof p) = encodeNFormula ψ + 1
        apply hchild p ψ _ hp
        have := Nat.left_le_pair (encodeTraceProof p) (encodeNFormula χ)
        simp only [encodeTraceProof]
        omega
  | disjRight χ p =>
    cases hp : inferTraceProof p with
    | none => simp [inferTraceProof, hp] at h
    | some ψ =>
      have he : NFormula.disj χ ψ = φ := by simpa [inferTraceProof, hp] using h
      subst φ
      let σ := proofRowEnvironment ρ ![encodeTraceProof (.disjRight χ p), encodeNFormula (.disj χ ψ), 0, encodeNFormula χ, encodeTraceProof p, encodeNFormula ψ, 0, Nat.pair (encodeNFormula χ) (encodeTraceProof p), Nat.pair (encodeNFormula χ) (encodeNFormula ψ), 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
      apply (number_nProofDisjRightRow σ).2
      refine ⟨rfl, by change encodeTraceProof (.disjRight χ p) = _; rw [encodeTraceProof]; rfl,
        rfl, rfl, ?_⟩
      · change Nat.beta (ρ 15) (encodeTraceProof p) = encodeNFormula ψ + 1
        apply hchild p ψ _ hp
        have := Nat.right_le_pair (encodeNFormula χ) (encodeTraceProof p)
        simp only [encodeTraceProof]
        omega
  | existsIntro i n body p =>
    cases hp : inferTraceProof p with
    | none => simp [inferTraceProof, hp] at h
    | some ψ =>
      by_cases hs : ψ = substituteNFormula i n body
      · have he : NFormula.existsReg i body = φ := by simpa [inferTraceProof, hp, hs] using h
        subst φ
        subst ψ
        let σ := proofRowEnvironment ρ ![encodeTraceProof (.existsIntro i n body p), encodeNFormula (.existsReg i body), encodeTraceProof p, encodeNFormula (substituteNFormula i n body), i, n, encodeNFormula body, Nat.pair (encodeNFormula body) (encodeTraceProof p), Nat.pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p)), Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p))), 0, 0, 0, 0, Nat.pair i (encodeNFormula body)]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
        apply (number_nProofExistsRow σ).2
        refine ⟨rfl, rfl, rfl, by change encodeTraceProof (.existsIntro i n body p) = _; rw [encodeTraceProof]; rfl,
          rfl, rfl, ?_, ?_⟩
        · change Nat.beta (ρ 15) (encodeTraceProof p) = encodeNFormula (substituteNFormula i n body) + 1
          apply hchild p (substituteNFormula i n body) _ hp
          have := Nat.right_le_pair (encodeNFormula body) (encodeTraceProof p)
          have := Nat.right_le_pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p))
          have := Nat.right_le_pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p)))
          simp only [encodeTraceProof]
          omega
        · exact (formulaSubstitutionValue_encode i n body).symm
      · simp [inferTraceProof, hp, hs] at h
  | bounded i k bound row children =>
    cases hb : closedValue bound with
    | none => simp [inferTraceProof, hb] at h
    | some B =>
      by_cases hc : k ≠ i ∧ children.length = B + 1 ∧ checkTraceChildren i row 0 children = true
      · have he : boundedAt i k bound row = φ := by simpa [inferTraceProof, hb, hc] using h
        subst φ
        obtain ⟨chain, hchain⟩ := traceChildrenChain_exists (ρ 15) i row children hc.2.2 (by
          intro q hq ψ hqψ
          apply hchild q ψ _ hqψ
          exact lt_trans (encodeTraceProof_lt_encodeTraceChildren_of_mem q children hq)
            (encodeTraceChildren_bounded_lt i k bound row children))
        let listCode := encodeTraceChildren children
        let p10 := Nat.pair (encodeNFormula row) listCode
        let p11 := Nat.pair (encodeATerm bound) p10
        let p12 := Nat.pair k p11
        let p13 := Nat.pair i p12
        let σ := proofRowEnvironment ρ ![encodeTraceProof (.bounded i k bound row children),
          encodeNFormula (boundedAt i k bound row), i, k, encodeATerm bound,
          encodeNFormula row, listCode, chain, B, B + 1, p10, p11, p12, p13, 0]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))⟩
        apply (number_traceProofBoundRow σ).2
        refine ⟨rfl, rfl, rfl, rfl,
          by change encodeTraceProof (.bounded i k bound row children) = _; rw [encodeTraceProof]; rfl,
          hc.1, ?_, rfl, rfl, hchain.1, ?_, ?_⟩
        · change B + 1 = closedEvaluationCode (encodeATerm bound)
          rw [closedEvaluationCode_encode, hb]; rfl
        · change Nat.beta chain (B + 1) = 0
          simpa only [hc.2.1] using hchain.2.1
        · intro j hj
          change j ≤ B at hj
          change ∃ head tail, Nat.beta chain j = Nat.pair head tail + 1 ∧
            Nat.beta chain (j + 1) = tail ∧
            Nat.beta (ρ 15) head = formulaSubstitutionValue i j (encodeNFormula row) + 1
          exact hchain.2.2 j (by rw [hc.2.1]; omega)
      · simp [inferTraceProof, hb, hc] at h

/-- A concrete beta code exists for the complete successful-checker table through
any requested bound. Rejected rows are zero; no rejection predicate is assumed. -/
theorem uniformTraceProofTable_exists (ρ : ℕ → ℕ) (bound : ℕ) :
    ∃ table, UniformTraceProofTable ρ table bound ∧
      ∀ code, code ≤ bound → Nat.beta table code = traceProofCheckingCode code := by
  let values := List.ofFn (fun i : Fin (bound + 1) => traceProofCheckingCode i)
  let table := traceSequenceCode values
  have lookup (code : ℕ) (hc : code ≤ bound) :
      Nat.beta table code = traceProofCheckingCode code := by
    have hi : code < values.length := by simpa [values] using Nat.lt_succ_of_le hc
    calc
      Nat.beta table code = values[code] := traceSequenceCode_lookup values ⟨code, hi⟩
      _ = traceProofCheckingCode code := by simp only [values, List.getElem_ofFn]
  refine ⟨table, ?_, lookup⟩
  intro code hc
  obtain ⟨p, rfl⟩ := encodeTraceProof_surjective code
  let base := Function.update (Function.update ρ 15 table) 16 (encodeTraceProof p)
  change numberFormula base uniformTraceProofRowFormula
  have hb15 : base 15 = table := by simp [base]
  have hb16 : base 16 = encodeTraceProof p := by simp [base]
  cases hi : inferTraceProof p with
  | none =>
    apply Or.inl
    rw [number_betaFormula]
    simp only [evalNumber, hb15, hb16, lookup _ hc, traceProofCheckingCode_encode, hi]
  | some e =>
    obtain ⟨σ, hσ, hs0, hs1, hs⟩ := traceProofRuleFormula_complete base p e hi (by
      intro q f hlt hq
      rw [hb15, lookup _ (by omega), traceProofCheckingCode_encode, hq])
    apply Or.inr
    apply (number_existsBelow base 15 _).2
    refine ⟨σ, hσ, ?_⟩
    have hs15 : σ 15 = table := (hσ 15 le_rfl).trans hb15
    have hs16 : σ 16 = encodeTraceProof p := (hσ 16 (by decide)).trans hb16
    simp only [numberFormula, number_betaFormula, evalNumber]
    refine ⟨hs0.trans hs16.symm, ?_, hs⟩
    rw [hs1, hs15, hs0, lookup _ hc, traceProofCheckingCode_encode, hi]

/-- Exact equivalence in both directions for all RAW proof and conclusion codes.
The left side is one fixed finite arithmetic formula, not a checker atom. -/
-- Review role: MAIN | Logicality.NativeArithmetic.number_uniformTraceProofFormula
theorem number_uniformTraceProofFormula (ρ : ℕ → ℕ) :
    numberFormula ρ uniformTraceProofFormula ↔ checkTraceProofCode (ρ 0) (ρ 1) = true := by
  constructor
  · exact uniformTraceProofFormula_sound ρ
  · intro hc
    obtain ⟨table, ht, hlookup⟩ := uniformTraceProofTable_exists ρ (ρ 0)
    apply (number_uniformTraceProofFormula_table ρ).2
    refine ⟨table, ?_, ht⟩
    exact ((hlookup (ρ 0) le_rfl).trans ((traceProofCheckingCode_eq_succ_iff _ _).2 hc)).symm


theorem native_uniformTraceProofFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) uniformTraceProofFormula ↔
      checkTraceProofCode (ρ 0) (ρ 1) = true :=
  (nativeFormula_prepare s ρ _).trans (number_uniformTraceProofFormula ρ)

/-- Acceptance of the existing code checker supplies the exact arithmetic graph
at both endpoints of a full reproductive event for every original admitted
source. The source kernel, frame, content and successor are unchanged. -/
theorem uniformTraceProofFormula_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (hc : checkTraceProofCode (ρ 0) (ρ 1) = true) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) uniformTraceProofFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) uniformTraceProofFormula := by
  apply preparedFormula_reproduction s hs ρ
  exact (number_uniformTraceProofFormula ρ).2 hc

end Drk.Logicality.NativeArithmetic
