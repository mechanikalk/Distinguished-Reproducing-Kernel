import Drk.Papers.Logicality.FormulaSubstitutionTrace

/-! One fixed arithmetic formula for the full seven-rule quantified checker.
Zero table entries are skipped; positive entries are exact conclusion codes plus
one. Child proof codes strictly descend. All external calls expand to existing
arithmetic formulas, including capture-aware formula substitution. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

def nProofArithmeticCall : NFormula :=
  .existsReg 0 (.conj (.equal (.ref 0) (.ref 2))
    (.existsReg 1 (.conj (.equal (.ref 1) (.ref 3)) uniformProofTraceFormula)))

theorem number_nProofArithmeticCall (ρ : ℕ → ℕ) :
    numberFormula ρ nProofArithmeticCall ↔ checkArithmeticProof (ρ 2) (ρ 3) = true := by
  simp only [nProofArithmeticCall, numberFormula, number_uniformProofTraceFormula, evalNumber]
  simp

def nProofSubstitutionCall : NFormula :=
  .existsReg 18 (.conj (.equal (.ref 18) (.ref 3))
    (.existsReg 0 (.conj (.equal (.ref 0) (.ref 4))
      (.existsReg 1 (.conj (.equal (.ref 1) (.ref 5))
        (.existsReg 2 (.conj (.equal (.ref 2) (.ref 6))
          (.existsReg 3 (.conj (.equal (.ref 3) (.ref 18)) formulaSubstitutionTraceFormula)))))))))

theorem number_nProofSubstitutionCall (ρ : ℕ → ℕ) :
    numberFormula ρ nProofSubstitutionCall ↔
      ρ 3 = formulaSubstitutionValue (ρ 4) (ρ 5) (ρ 6) := by
  simp only [nProofSubstitutionCall, numberFormula, number_formulaSubstitutionTraceFormula, evalNumber]
  simp

def nProofEqRow : NFormula :=
  (.conj (.equal (.ref 0) (.times (.lit 7) (.ref 2)))
    (.conj (.equal (.ref 1) (.times (.lit 5) (.ref 3)))
    nProofArithmeticCall))

theorem number_nProofEqRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofEqRow ↔
      ρ 0 = 7 * ρ 2 ∧ ρ 1 = 5 * ρ 3 ∧ checkArithmeticProof (ρ 2) (ρ 3) = true := by
  simp only [nProofEqRow, numberFormula, evalNumber, number_nProofArithmeticCall]

def nProofNeRow : NFormula :=
  (.conj (pairFormula (.ref 10) (.ref 11) (.ref 3))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 3)) (.lit 1)))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.times (.lit 5) (.ref 3))) (.lit 3)))
    (.conj (proofClosedCall 10 12)
    (.conj (proofClosedCall 11 13)
    (.conj (lessFormula (.lit 0) (.ref 12))
    (.conj (lessFormula (.lit 0) (.ref 13))
    (.neg (.equal (.ref 12) (.ref 13))))))))))

theorem number_nProofNeRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofNeRow ↔
      ρ 3 = Nat.pair (ρ 10) (ρ 11) ∧ ρ 0 = 7 * ρ 3 + 1 ∧ ρ 1 = 5 * (5 * ρ 3) + 3 ∧
      ρ 12 = closedEvaluationCode (ρ 10) ∧ ρ 13 = closedEvaluationCode (ρ 11) ∧
      0 < ρ 12 ∧ 0 < ρ 13 ∧ ρ 12 ≠ ρ 13 := by
  simp only [nProofNeRow, numberFormula, evalNumber, number_pairFormula, number_proofClosedCall ρ 10 12 (by decide) (by decide), number_proofClosedCall ρ 11 13 (by decide) (by decide), number_lessFormula]

def nProofConjRow : NFormula :=
  (.conj (pairFormula (.ref 2) (.ref 4) (.ref 7))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 7)) (.lit 2)))
    (.conj (pairFormula (.ref 3) (.ref 5) (.ref 8))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.ref 8)) (.lit 1)))
    (.conj leftProofChildFormula
    rightProofChildFormula)))))

theorem number_nProofConjRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofConjRow ↔
      ρ 7 = Nat.pair (ρ 2) (ρ 4) ∧ ρ 0 = 7 * ρ 7 + 2 ∧
      ρ 8 = Nat.pair (ρ 3) (ρ 5) ∧ ρ 1 = 5 * ρ 8 + 1 ∧
      Nat.beta (ρ 15) (ρ 2) = ρ 3 + 1 ∧ Nat.beta (ρ 15) (ρ 4) = ρ 5 + 1 := by
  simp only [nProofConjRow, numberFormula, evalNumber, number_pairFormula, number_leftProofChildFormula, number_rightProofChildFormula]

def nProofDisjLeftRow : NFormula :=
  (.conj (pairFormula (.ref 2) (.ref 5) (.ref 7))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 7)) (.lit 3)))
    (.conj (pairFormula (.ref 3) (.ref 5) (.ref 8))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.ref 8)) (.lit 2)))
    leftProofChildFormula))))

theorem number_nProofDisjLeftRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofDisjLeftRow ↔
      ρ 7 = Nat.pair (ρ 2) (ρ 5) ∧ ρ 0 = 7 * ρ 7 + 3 ∧
      ρ 8 = Nat.pair (ρ 3) (ρ 5) ∧ ρ 1 = 5 * ρ 8 + 2 ∧
      Nat.beta (ρ 15) (ρ 2) = ρ 3 + 1 := by
  simp only [nProofDisjLeftRow, numberFormula, evalNumber, number_pairFormula, number_leftProofChildFormula]

def nProofDisjRightRow : NFormula :=
  (.conj (pairFormula (.ref 3) (.ref 4) (.ref 7))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 7)) (.lit 4)))
    (.conj (pairFormula (.ref 3) (.ref 5) (.ref 8))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.ref 8)) (.lit 2)))
    rightProofChildFormula))))

theorem number_nProofDisjRightRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofDisjRightRow ↔
      ρ 7 = Nat.pair (ρ 3) (ρ 4) ∧ ρ 0 = 7 * ρ 7 + 4 ∧
      ρ 8 = Nat.pair (ρ 3) (ρ 5) ∧ ρ 1 = 5 * ρ 8 + 2 ∧
      Nat.beta (ρ 15) (ρ 4) = ρ 5 + 1 := by
  simp only [nProofDisjRightRow, numberFormula, evalNumber, number_pairFormula, number_rightProofChildFormula]

def nProofExistsRow : NFormula :=
  (.conj (pairFormula (.ref 6) (.ref 2) (.ref 7))
    (.conj (pairFormula (.ref 5) (.ref 7) (.ref 8))
    (.conj (pairFormula (.ref 4) (.ref 8) (.ref 9))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 9)) (.lit 5)))
    (.conj (pairFormula (.ref 4) (.ref 6) (.ref 14))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.ref 14)) (.lit 4)))
    (.conj leftProofChildFormula
    nProofSubstitutionCall)))))))

theorem number_nProofExistsRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofExistsRow ↔
      ρ 7 = Nat.pair (ρ 6) (ρ 2) ∧ ρ 8 = Nat.pair (ρ 5) (ρ 7) ∧
      ρ 9 = Nat.pair (ρ 4) (ρ 8) ∧ ρ 0 = 7 * ρ 9 + 5 ∧
      ρ 14 = Nat.pair (ρ 4) (ρ 6) ∧ ρ 1 = 5 * ρ 14 + 4 ∧
      Nat.beta (ρ 15) (ρ 2) = ρ 3 + 1 ∧
      ρ 3 = formulaSubstitutionValue (ρ 4) (ρ 5) (ρ 6) := by
  simp only [nProofExistsRow, numberFormula, evalNumber, number_pairFormula, number_nProofSubstitutionCall, number_leftProofChildFormula]

def nProofAllRow : NFormula :=
  (.conj (pairFormula (.ref 4) (.ref 2) (.ref 7))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 7)) (.lit 6)))
    (.conj (pairFormula (.ref 4) (.plus (.times (.lit 5) (.ref 3)) (.lit 3)) (.ref 8))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.plus (.times (.lit 5) (.ref 8)) (.lit 4))) (.lit 3)))
    leftProofChildFormula))))

theorem number_nProofAllRow (ρ : ℕ → ℕ) :
    numberFormula ρ nProofAllRow ↔
      ρ 7 = Nat.pair (ρ 4) (ρ 2) ∧ ρ 0 = 7 * ρ 7 + 6 ∧
      ρ 8 = Nat.pair (ρ 4) (5 * ρ 3 + 3) ∧ ρ 1 = 5 * (5 * ρ 8 + 4) + 3 ∧
      Nat.beta (ρ 15) (ρ 2) = ρ 3 + 1 := by
  simp only [nProofAllRow, numberFormula, evalNumber, number_pairFormula, number_leftProofChildFormula]

def nProofRuleFormula : NFormula :=
  (.disj nProofEqRow
    (.disj nProofNeRow
    (.disj nProofConjRow
    (.disj nProofDisjLeftRow
    (.disj nProofDisjRightRow
    (.disj nProofExistsRow
    nProofAllRow))))))

/-- Every successful arithmetic rule row has a real checked conclusion. Only
strictly earlier positive table entries may serve as proof premises. -/
theorem nProofRuleFormula_checked (ρ : ℕ → ℕ)
    (h : numberFormula ρ nProofRuleFormula)
    (ih : ∀ c, c < ρ 0 → ∀ f, Nat.beta (ρ 15) c = f + 1 → checkNProof c f = true) :
    checkNProof (ρ 0) (ρ 1) = true := by
  simp only [nProofRuleFormula, numberFormula] at h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨hp, hf, hc⟩ := (number_nProofEqRow ρ).1 h
    obtain ⟨p, he⟩ := encodeAProof_surjective (ρ 2)
    obtain ⟨e, hg⟩ := encodeEquation_surjective (ρ 3)
    have hi : inferAProof p = some e := (checkArithmeticProof_encode p e).1 (by simpa only [he, hg] using hc)
    have hp' : ρ 0 = encodeNProof (.eq p) := by simpa only [encodeNProof, he] using hp
    have hf' : ρ 1 = encodeNFormula (.equal e.1 e.2) := by simpa only [encodeNFormula, hg] using hf
    rw [hp', hf', checkNProof_encode]
    simp [inferNProof, hi]
  · obtain ⟨he, hp, hf, hl, hr, hpl, hpr, hne⟩ := (number_nProofNeRow ρ).1 h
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
        have hxy : x ≠ y := by
          simp only [hca, hcb, closedResultCode] at hl hr
          omega
        have hcheck : checkClosedNe a b = true := by simp [checkClosedNe, hca, hcb, hxy]
        have he' : ρ 3 = encodeEquation (a, b) := by simpa only [encodeEquation, ha, hb] using he
        have hp' : ρ 0 = encodeNProof (.neqClosed a b) := by simpa only [encodeNProof, he'] using hp
        have hf' : ρ 1 = encodeNFormula (.neg (.equal a b)) := by simpa only [encodeNFormula, he'] using hf
        rw [hp', hf', checkNProof_encode]
        simp [inferNProof, hcheck]
  · obtain ⟨hpair, hp, hforms, hf, hl, hr⟩ := (number_nProofConjRow ρ).1 h
    have hll := Nat.left_le_pair (ρ 2) (ρ 4)
    have hrr := Nat.right_le_pair (ρ 2) (ρ 4)
    have hcl := ih (ρ 2) (by omega) (ρ 3) hl
    have hcr := ih (ρ 4) (by omega) (ρ 5) hr
    obtain ⟨p, hpc⟩ := encodeNProof_surjective (ρ 2)
    obtain ⟨q, hqc⟩ := encodeNProof_surjective (ρ 4)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    obtain ⟨ψ, hgc⟩ := encodeNFormula_surjective (ρ 5)
    have hip := (checkNProof_encode p φ).1 (by simpa only [hpc, hfc] using hcl)
    have hiq := (checkNProof_encode q ψ).1 (by simpa only [hqc, hgc] using hcr)
    have hp' : ρ 0 = encodeNProof (.conj p q) := by simp only [encodeNProof, hpc, hqc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.conj φ ψ) := by simp only [encodeNFormula, hfc, hgc, ← hforms, hf]
    rw [hp', hf', checkNProof_encode]
    simp [inferNProof, hip, hiq]
  · obtain ⟨hpair, hp, hforms, hf, hl⟩ := (number_nProofDisjLeftRow ρ).1 h
    have hll := Nat.left_le_pair (ρ 2) (ρ 5)
    have hc := ih (ρ 2) (by omega) (ρ 3) hl
    obtain ⟨p, hpc⟩ := encodeNProof_surjective (ρ 2)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    obtain ⟨ψ, hgc⟩ := encodeNFormula_surjective (ρ 5)
    have hip := (checkNProof_encode p φ).1 (by simpa only [hpc, hfc] using hc)
    have hp' : ρ 0 = encodeNProof (.disjLeft p ψ) := by simp only [encodeNProof, hpc, hgc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.disj φ ψ) := by simp only [encodeNFormula, hfc, hgc, ← hforms, hf]
    rw [hp', hf', checkNProof_encode]
    simp [inferNProof, hip]
  · obtain ⟨hpair, hp, hforms, hf, hr⟩ := (number_nProofDisjRightRow ρ).1 h
    have hrr := Nat.right_le_pair (ρ 3) (ρ 4)
    have hc := ih (ρ 4) (by omega) (ρ 5) hr
    obtain ⟨q, hqc⟩ := encodeNProof_surjective (ρ 4)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    obtain ⟨ψ, hgc⟩ := encodeNFormula_surjective (ρ 5)
    have hiq := (checkNProof_encode q ψ).1 (by simpa only [hqc, hgc] using hc)
    have hp' : ρ 0 = encodeNProof (.disjRight φ q) := by simp only [encodeNProof, hfc, hqc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.disj φ ψ) := by simp only [encodeNFormula, hfc, hgc, ← hforms, hf]
    rw [hp', hf', checkNProof_encode]
    simp [inferNProof, hiq]
  · obtain ⟨hpair, hpair', hpair'', hp, hform, hf, hl, hsub⟩ := (number_nProofExistsRow ρ).1 h
    have hrr := Nat.right_le_pair (ρ 6) (ρ 2)
    have hrr' := Nat.right_le_pair (ρ 5) (ρ 7)
    have hrr'' := Nat.right_le_pair (ρ 4) (ρ 8)
    have hc := ih (ρ 2) (by omega) (ρ 3) hl
    obtain ⟨p, hpc⟩ := encodeNProof_surjective (ρ 2)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 6)
    have hsub' : ρ 3 = encodeNFormula (substituteNFormula (ρ 4) (ρ 5) φ) := by
      simpa only [← hfc, formulaSubstitutionValue_encode] using hsub
    have hip := (checkNProof_encode p (substituteNFormula (ρ 4) (ρ 5) φ)).1
      (by simpa only [hpc, ← hsub'] using hc)
    have hp' : ρ 0 = encodeNProof (.existsIntro (ρ 4) (ρ 5) φ p) := by
      simp only [encodeNProof, hfc, hpc, ← hpair, ← hpair', ← hpair'', hp]
    have hf' : ρ 1 = encodeNFormula (.existsReg (ρ 4) φ) := by
      simp only [encodeNFormula, hfc, ← hform, hf]
    rw [hp', hf', checkNProof_encode]
    simp [inferNProof, hip]
  · obtain ⟨hpair, hp, hform, hf, hl⟩ := (number_nProofAllRow ρ).1 h
    have hrr := Nat.right_le_pair (ρ 4) (ρ 2)
    have hc := ih (ρ 2) (by omega) (ρ 3) hl
    obtain ⟨p, hpc⟩ := encodeNProof_surjective (ρ 2)
    obtain ⟨φ, hfc⟩ := encodeNFormula_surjective (ρ 3)
    have hip := (checkNProof_encode p φ).1 (by simpa only [hpc, hfc] using hc)
    have hp' : ρ 0 = encodeNProof (.allIntro (ρ 4) p) := by
      simp only [encodeNProof, hpc, ← hpair, hp]
    have hf' : ρ 1 = encodeNFormula (.neg (.existsReg (ρ 4) (.neg φ))) := by
      simp only [encodeNFormula, hfc, ← hform, hf]
    rw [hp', hf', checkNProof_encode]
    simp [inferNProof, hip]

/-- A row is skipped or carries a positive, fully checked local derivation.
Only registers 15 (table) and 16 (row index) are free. -/
def uniformNProofRowFormula : NFormula :=
  .disj (betaFormula (.ref 15) (.ref 16) (.lit 0))
    (existsBelow 15 (.conj (.equal (.ref 0) (.ref 16))
      (.conj (betaFormula (.ref 15) (.ref 0) (.plus (.ref 1) (.lit 1))) nProofRuleFormula)))

/-- One fixed formula for every proof/conclusion code, with a bounded universal
expanded using negation and existence. Its only free inputs are registers 0/1. -/
def uniformNProofTraceFormula : NFormula :=
  .existsReg 15 (.conj (betaFormula (.ref 15) (.ref 0) (.plus (.ref 1) (.lit 1)))
    (.neg (.existsReg 16 (.conj (.neg (lessFormula (.ref 0) (.ref 16)))
      (.neg uniformNProofRowFormula)))))

/-- The expanded bounded table condition, retaining the original environment
only to state the literal binder interpretation. It is not a formula atom. -/
def UniformNProofTable (ρ : ℕ → ℕ) (table bound : ℕ) : Prop :=
  ∀ code, code ≤ bound → numberFormula
    (Function.update (Function.update ρ 15 table) 16 code) uniformNProofRowFormula

theorem number_uniformNProofTraceFormula_table (ρ : ℕ → ℕ) :
    numberFormula ρ uniformNProofTraceFormula ↔
      ∃ table, ρ 1 + 1 = Nat.beta table (ρ 0) ∧ UniformNProofTable ρ table (ρ 0) := by
  simp only [uniformNProofTraceFormula, numberFormula, number_betaFormula,
    number_lessFormula, evalNumber, Function.update_apply]
  simp only [show (0 : ℕ) ≠ 15 by decide, show (1 : ℕ) ≠ 15 by decide,
    show (0 : ℕ) ≠ 16 by decide, if_false, if_true, not_exists, not_and, not_not]
  simp only [UniformNProofTable, Nat.not_lt]

/-- A positive entry in any table satisfying the expanded rows is accepted by
the quantified checker. Soundness is proved by strict induction on the proof code;
skipped zero rows can never be used as a child or root. -/
theorem uniformNProofTable_checked (ρ : ℕ → ℕ) (table bound : ℕ)
    (ht : UniformNProofTable ρ table bound) (code : ℕ) (hc : code ≤ bound)
    (e : ℕ) (he : Nat.beta table code = e + 1) :
    checkNProof code e = true := by
  induction code using Nat.strong_induction_on generalizing e with
  | h code ih =>
    have hrow := ht code hc
    simp only [uniformNProofRowFormula, numberFormula, number_betaFormula,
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
      apply nProofRuleFormula_checked σ hbody.2.2
      intro c hlt f hf
      have hlt' : c < code := by simpa only [hs0] using hlt
      apply ih c hlt' (by omega) f
      simpa only [hs15] using hf

/-- Uniform arithmetic proof-graph soundness on arbitrary raw codes. -/
theorem uniformNProofTraceFormula_sound (ρ : ℕ → ℕ)
    (h : numberFormula ρ uniformNProofTraceFormula) :
    checkNProof (ρ 0) (ρ 1) = true := by
  obtain ⟨table, he, ht⟩ := (number_uniformNProofTraceFormula_table ρ).1 h
  exact uniformNProofTable_checked ρ table (ρ 0) ht (ρ 0) le_rfl (ρ 1) he.symm

/-- Total result code of the actual decoder and inference checker. This
computable function supplies completeness witnesses; it is never a formula atom. -/
def nProofCheckingCode (code : ℕ) : ℕ :=
  match (decodeNProof code).bind inferNProof with
  | none => 0
  | some e => encodeNFormula e + 1

theorem nProofCheckingCode_encode (p : NProof) :
    nProofCheckingCode (encodeNProof p) =
      match inferNProof p with | none => 0 | some e => encodeNFormula e + 1 := by
  simp only [nProofCheckingCode, decode_encodeNProof, Option.bind_some]

/-- Positive total-result codes are exactly the quantified checker's accepted
conclusions. Failure has the separate code zero, not an arbitrary conclusion. -/
theorem nProofCheckingCode_eq_succ_iff (code result : ℕ) :
    nProofCheckingCode code = result + 1 ↔ checkNProof code result = true := by
  obtain ⟨p, rfl⟩ := encodeNProof_surjective code
  obtain ⟨e, rfl⟩ := encodeNFormula_surjective result
  rw [nProofCheckingCode_encode, checkNProof_encode]
  cases hi : inferNProof p with
  | none => simp
  | some f => simp only [Nat.add_right_cancel_iff, Option.some.injEq,
      encodeNFormula_injective.eq_iff]

set_option maxHeartbeats 600000 in
/-- Accepted syntax supplies every row witness. Premise rows are derived from
actual smaller accepted proofs, rather than supplied semantic truth. -/
theorem nProofRuleFormula_complete (ρ : ℕ → ℕ) (p : NProof) (φ : NFormula)
    (h : inferNProof p = some φ)
    (hchild : ∀ q ψ, encodeNProof q < encodeNProof p → inferNProof q = some ψ →
      Nat.beta (ρ 15) (encodeNProof q) = encodeNFormula ψ + 1) :
    ∃ σ, (∀ i, 15 ≤ i → σ i = ρ i) ∧ σ 0 = encodeNProof p ∧
      σ 1 = encodeNFormula φ ∧ numberFormula σ nProofRuleFormula := by
  cases p with
  | eq p =>
    cases hp : inferAProof p with
    | none => simp [inferNProof, hp] at h
    | some e =>
      have he : NFormula.equal e.1 e.2 = φ := by simpa [inferNProof, hp] using h
      subst φ
      let σ := proofRowEnvironment ρ ![encodeNProof (.eq p), encodeNFormula (.equal e.1 e.2),
        encodeAProof p, encodeEquation e, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inl ?_⟩
      apply (number_nProofEqRow σ).2
      exact ⟨rfl, rfl, (checkArithmeticProof_encode p e).2 hp⟩
  | neqClosed a b =>
    by_cases hc : checkClosedNe a b = true
    · have he : NFormula.neg (.equal a b) = φ := by simpa [inferNProof, hc] using h
      subst φ
      cases ha : closedValue a with
      | none => simp [checkClosedNe, ha] at hc
      | some x =>
        cases hb : closedValue b with
        | none => simp [checkClosedNe, ha, hb] at hc
        | some y =>
          have hxy : x ≠ y := by simpa [checkClosedNe, ha, hb] using hc
          let σ := proofRowEnvironment ρ ![encodeNProof (.neqClosed a b), encodeNFormula (.neg (.equal a b)),
            0, encodeEquation (a, b), 0, 0, 0, 0, 0, 0, encodeATerm a, encodeATerm b, x + 1, y + 1, 0]
          refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inl ?_)⟩
          apply (number_nProofNeRow σ).2
          refine ⟨rfl, rfl, rfl, ?_, ?_, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_⟩
          · change x + 1 = closedEvaluationCode (encodeATerm a)
            rw [closedEvaluationCode_encode, ha]; rfl
          · change y + 1 = closedEvaluationCode (encodeATerm b)
            rw [closedEvaluationCode_encode, hb]; rfl
          · change x + 1 ≠ y + 1
            omega
    · simp [inferNProof, hc] at h
  | conj p q =>
    cases hp : inferNProof p with
    | none => simp [inferNProof, hp] at h
    | some ψ =>
      cases hq : inferNProof q with
      | none => simp [inferNProof, hp, hq] at h
      | some χ =>
        have he : NFormula.conj ψ χ = φ := by simpa [inferNProof, hp, hq] using h
        subst φ
        let σ := proofRowEnvironment ρ ![encodeNProof (.conj p q), encodeNFormula (.conj ψ χ), encodeNProof p, encodeNFormula ψ, encodeNProof q, encodeNFormula χ, 0, Nat.pair (encodeNProof p) (encodeNProof q), Nat.pair (encodeNFormula ψ) (encodeNFormula χ), 0, 0, 0, 0, 0, 0]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inl ?_))⟩
        apply (number_nProofConjRow σ).2
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
        · change Nat.beta (ρ 15) (encodeNProof p) = encodeNFormula ψ + 1
          apply hchild p ψ _ hp
          have := Nat.left_le_pair (encodeNProof p) (encodeNProof q)
          simp only [encodeNProof]
          omega
        · change Nat.beta (ρ 15) (encodeNProof q) = encodeNFormula χ + 1
          apply hchild q χ _ hq
          have := Nat.right_le_pair (encodeNProof p) (encodeNProof q)
          simp only [encodeNProof]
          omega
  | disjLeft p χ =>
    cases hp : inferNProof p with
    | none => simp [inferNProof, hp] at h
    | some ψ =>
      have he : NFormula.disj ψ χ = φ := by simpa [inferNProof, hp] using h
      subst φ
      let σ := proofRowEnvironment ρ ![encodeNProof (.disjLeft p χ), encodeNFormula (.disj ψ χ), encodeNProof p, encodeNFormula ψ, 0, encodeNFormula χ, 0, Nat.pair (encodeNProof p) (encodeNFormula χ), Nat.pair (encodeNFormula ψ) (encodeNFormula χ), 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      apply (number_nProofDisjLeftRow σ).2
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      · change Nat.beta (ρ 15) (encodeNProof p) = encodeNFormula ψ + 1
        apply hchild p ψ _ hp
        have := Nat.left_le_pair (encodeNProof p) (encodeNFormula χ)
        simp only [encodeNProof]
        omega
  | disjRight χ p =>
    cases hp : inferNProof p with
    | none => simp [inferNProof, hp] at h
    | some ψ =>
      have he : NFormula.disj χ ψ = φ := by simpa [inferNProof, hp] using h
      subst φ
      let σ := proofRowEnvironment ρ ![encodeNProof (.disjRight χ p), encodeNFormula (.disj χ ψ), 0, encodeNFormula χ, encodeNProof p, encodeNFormula ψ, 0, Nat.pair (encodeNFormula χ) (encodeNProof p), Nat.pair (encodeNFormula χ) (encodeNFormula ψ), 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
      apply (number_nProofDisjRightRow σ).2
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      · change Nat.beta (ρ 15) (encodeNProof p) = encodeNFormula ψ + 1
        apply hchild p ψ _ hp
        have := Nat.right_le_pair (encodeNFormula χ) (encodeNProof p)
        simp only [encodeNProof]
        omega
  | existsIntro i n body p =>
    cases hp : inferNProof p with
    | none => simp [inferNProof, hp] at h
    | some ψ =>
      by_cases hs : ψ = substituteNFormula i n body
      · have he : NFormula.existsReg i body = φ := by simpa [inferNProof, hp, hs] using h
        subst φ
        subst ψ
        let σ := proofRowEnvironment ρ ![encodeNProof (.existsIntro i n body p), encodeNFormula (.existsReg i body), encodeNProof p, encodeNFormula (substituteNFormula i n body), i, n, encodeNFormula body, Nat.pair (encodeNFormula body) (encodeNProof p), Nat.pair n (Nat.pair (encodeNFormula body) (encodeNProof p)), Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeNProof p))), 0, 0, 0, 0, Nat.pair i (encodeNFormula body)]
        refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
        apply (number_nProofExistsRow σ).2
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · change Nat.beta (ρ 15) (encodeNProof p) = encodeNFormula (substituteNFormula i n body) + 1
          apply hchild p (substituteNFormula i n body) _ hp
          have := Nat.right_le_pair (encodeNFormula body) (encodeNProof p)
          have := Nat.right_le_pair n (Nat.pair (encodeNFormula body) (encodeNProof p))
          have := Nat.right_le_pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeNProof p)))
          simp only [encodeNProof]
          omega
        · exact (formulaSubstitutionValue_encode i n body).symm
      · simp [inferNProof, hp, hs] at h
  | allIntro i p =>
    cases hp : inferNProof p with
    | none => simp [inferNProof, hp] at h
    | some ψ =>
      have he : NFormula.neg (.existsReg i (.neg ψ)) = φ := by simpa [inferNProof, hp] using h
      subst φ
      let σ := proofRowEnvironment ρ ![encodeNProof (.allIntro i p), encodeNFormula (.neg (.existsReg i (.neg ψ))), encodeNProof p, encodeNFormula ψ, i, 0, 0, Nat.pair i (encodeNProof p), Nat.pair i (5 * encodeNFormula ψ + 3), 0, 0, 0, 0, 0, 0]
      refine ⟨σ, proofRowEnvironment_agrees ρ _, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))⟩
      apply (number_nProofAllRow σ).2
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      · change Nat.beta (ρ 15) (encodeNProof p) = encodeNFormula ψ + 1
        apply hchild p ψ _ hp
        have := Nat.right_le_pair i (encodeNProof p)
        simp only [encodeNProof]
        omega

/-- A concrete beta code exists for the complete successful-checker table through
any requested bound. Rejected rows are zero; no rejection predicate is assumed. -/
theorem uniformNProofTable_exists (ρ : ℕ → ℕ) (bound : ℕ) :
    ∃ table, UniformNProofTable ρ table bound ∧
      ∀ code, code ≤ bound → Nat.beta table code = nProofCheckingCode code := by
  let values := List.ofFn (fun i : Fin (bound + 1) => nProofCheckingCode i)
  let table := traceSequenceCode values
  have lookup (code : ℕ) (hc : code ≤ bound) :
      Nat.beta table code = nProofCheckingCode code := by
    have hi : code < values.length := by simpa [values] using Nat.lt_succ_of_le hc
    calc
      Nat.beta table code = values[code] := traceSequenceCode_lookup values ⟨code, hi⟩
      _ = nProofCheckingCode code := by simp only [values, List.getElem_ofFn]
  refine ⟨table, ?_, lookup⟩
  intro code hc
  obtain ⟨p, rfl⟩ := encodeNProof_surjective code
  let base := Function.update (Function.update ρ 15 table) 16 (encodeNProof p)
  change numberFormula base uniformNProofRowFormula
  have hb15 : base 15 = table := by simp [base]
  have hb16 : base 16 = encodeNProof p := by simp [base]
  cases hi : inferNProof p with
  | none =>
    apply Or.inl
    rw [number_betaFormula]
    simp only [evalNumber, hb15, hb16, lookup _ hc, nProofCheckingCode_encode, hi]
  | some e =>
    obtain ⟨σ, hσ, hs0, hs1, hs⟩ := nProofRuleFormula_complete base p e hi (by
      intro q f hlt hq
      rw [hb15, lookup _ (by omega), nProofCheckingCode_encode, hq])
    apply Or.inr
    apply (number_existsBelow base 15 _).2
    refine ⟨σ, hσ, ?_⟩
    have hs15 : σ 15 = table := (hσ 15 le_rfl).trans hb15
    have hs16 : σ 16 = encodeNProof p := (hσ 16 (by decide)).trans hb16
    simp only [numberFormula, number_betaFormula, evalNumber]
    refine ⟨hs0.trans hs16.symm, ?_, hs⟩
    rw [hs1, hs15, hs0, lookup _ hc, nProofCheckingCode_encode, hi]

/-- Exact equivalence in both directions for all RAW proof and conclusion codes.
The left side is one fixed finite arithmetic formula, not a checker atom. -/
-- Review role: MAIN | Logicality.NativeArithmetic.number_uniformNProofTraceFormula
theorem number_uniformNProofTraceFormula (ρ : ℕ → ℕ) :
    numberFormula ρ uniformNProofTraceFormula ↔ checkNProof (ρ 0) (ρ 1) = true := by
  constructor
  · exact uniformNProofTraceFormula_sound ρ
  · intro hc
    obtain ⟨table, ht, hlookup⟩ := uniformNProofTable_exists ρ (ρ 0)
    apply (number_uniformNProofTraceFormula_table ρ).2
    refine ⟨table, ?_, ht⟩
    exact ((hlookup (ρ 0) le_rfl).trans ((nProofCheckingCode_eq_succ_iff _ _).2 hc)).symm


theorem native_uniformNProofTraceFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) uniformNProofTraceFormula ↔
      checkNProof (ρ 0) (ρ 1) = true :=
  (nativeFormula_prepare s ρ _).trans (number_uniformNProofTraceFormula ρ)

end Drk.Logicality.NativeArithmetic
