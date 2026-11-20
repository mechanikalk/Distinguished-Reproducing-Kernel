import Drk.Papers.Logicality.QuantifiedProofChecking

/-! Uniform arithmetic representation of capture-aware numeral substitution in
quantified formulas. A finite beta table follows the actual formula syntax;
binder shadowing stops replacement. No formula-substitution atom is introduced. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

def formulaSubstitutionValue (i n input : ℕ) : ℕ :=
  match decodeNFormula input with
  | some φ => encodeNFormula (substituteNFormula i n φ)
  | none => 0

theorem formulaSubstitutionValue_encode (i n : ℕ) (φ : NFormula) :
    formulaSubstitutionValue i n (encodeNFormula φ) =
      encodeNFormula (substituteNFormula i n φ) := by
  simp [formulaSubstitutionValue, decode_encodeNFormula]

def FormulaSubstitutionStep (i n : ℕ) (v : ℕ → ℕ) (input : ℕ) : Prop :=
  (∃ e, input = 5 * e ∧ v input = 5 * equationSubstitutionValue i (4 * n) e) ∨
  (∃ a b, input = 5 * Nat.pair a b + 1 ∧ v input = 5 * Nat.pair (v a) (v b) + 1) ∨
  (∃ a b, input = 5 * Nat.pair a b + 2 ∧ v input = 5 * Nat.pair (v a) (v b) + 2) ∨
  (∃ a, input = 5 * a + 3 ∧ v input = 5 * v a + 3) ∨
  (∃ j a, input = 5 * Nat.pair j a + 4 ∧
    v input = if j = i then input else 5 * Nat.pair j (v a) + 4)

def formulaSubstitutionNode (i n : ℕ) (v : ℕ → ℕ) : NFormula → ℕ
  | .equal a b => 5 * equationSubstitutionValue i (4 * n) (encodeEquation (a, b))
  | .conj a b => 5 * Nat.pair (v (encodeNFormula a)) (v (encodeNFormula b)) + 1
  | .disj a b => 5 * Nat.pair (v (encodeNFormula a)) (v (encodeNFormula b)) + 2
  | .neg a => 5 * v (encodeNFormula a) + 3
  | .existsReg j a => if j = i then encodeNFormula (.existsReg j a)
      else 5 * Nat.pair j (v (encodeNFormula a)) + 4

theorem formulaSubstitutionStep_encode (i n : ℕ) (v : ℕ → ℕ) (φ : NFormula) :
    FormulaSubstitutionStep i n v (encodeNFormula φ) ↔
      v (encodeNFormula φ) = formulaSubstitutionNode i n v φ := by
  constructor
  · intro h
    cases φ with
    | equal a b =>
      rcases h with ⟨e, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, hk, hv⟩ | ⟨k, c, hk, hv⟩
      · have he : e = encodeEquation (a, b) := by simp only [encodeNFormula] at hk; omega
        subst e
        exact hv
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
    | conj a b =>
      rcases h with ⟨e, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, hk, hv⟩ | ⟨k, c, hk, hv⟩
      · simp only [encodeNFormula] at hk; omega
      · have he : Nat.pair (encodeNFormula a) (encodeNFormula b) = Nat.pair c d := by
          simp only [encodeNFormula] at hk; omega
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp he
        exact hv
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
    | disj a b =>
      rcases h with ⟨e, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, hk, hv⟩ | ⟨k, c, hk, hv⟩
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · have he : Nat.pair (encodeNFormula a) (encodeNFormula b) = Nat.pair c d := by
          simp only [encodeNFormula] at hk; omega
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp he
        exact hv
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
    | neg a =>
      rcases h with ⟨e, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, hk, hv⟩ | ⟨k, c, hk, hv⟩
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · have he : c = encodeNFormula a := by simp only [encodeNFormula] at hk; omega
        subst c
        exact hv
      · simp only [encodeNFormula] at hk; omega
    | existsReg j a =>
      rcases h with ⟨e, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, hk, hv⟩ | ⟨k, c, hk, hv⟩
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · simp only [encodeNFormula] at hk; omega
      · have he : Nat.pair j (encodeNFormula a) = Nat.pair k c := by
          simp only [encodeNFormula] at hk; omega
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp he
        exact hv
  · intro h
    cases φ with
    | equal a b => exact .inl ⟨encodeEquation (a, b), rfl, h⟩
    | conj a b => exact .inr (.inl ⟨encodeNFormula a, encodeNFormula b, rfl, h⟩)
    | disj a b => exact .inr (.inr (.inl ⟨encodeNFormula a, encodeNFormula b, rfl, h⟩))
    | neg a => exact .inr (.inr (.inr (.inl ⟨encodeNFormula a, rfl, h⟩)))
    | existsReg j a => exact .inr (.inr (.inr (.inr ⟨j, encodeNFormula a, rfl, h⟩)))

theorem formulaSubstitutionValue_step (i n input : ℕ) :
    FormulaSubstitutionStep i n (formulaSubstitutionValue i n) input := by
  obtain ⟨φ, rfl⟩ := encodeNFormula_surjective input
  rw [formulaSubstitutionStep_encode, formulaSubstitutionValue_encode]
  cases φ with
  | equal a b =>
    exact congrArg (5 * ·) (equationSubstitutionValue_encode i (.lit n) (a, b)).symm
  | conj a b | disj a b | neg a =>
    simp only [substituteNFormula, encodeNFormula, formulaSubstitutionNode,
      formulaSubstitutionValue_encode]
  | existsReg j a =>
    by_cases h : j = i <;> simp [substituteNFormula, formulaSubstitutionNode, h,
      encodeNFormula, formulaSubstitutionValue_encode]

theorem formulaSubstitutionSteps_sound (i n : ℕ) (φ : NFormula) (v : ℕ → ℕ)
    (bound : ℕ) (h : ∀ c ≤ bound, FormulaSubstitutionStep i n v c)
    (hb : encodeNFormula φ ≤ bound) :
    v (encodeNFormula φ) = encodeNFormula (substituteNFormula i n φ) := by
  induction φ with
  | equal a b =>
    have hv := (formulaSubstitutionStep_encode i n v (.equal a b)).1 (h _ hb)
    exact hv.trans (congrArg (5 * ·) (equationSubstitutionValue_encode i (.lit n) (a, b)))
  | conj a b ha hb' | disj a b ha hb' =>
    have hl := Nat.left_le_pair (encodeNFormula a) (encodeNFormula b)
    have hr := Nat.right_le_pair (encodeNFormula a) (encodeNFormula b)
    have hla : encodeNFormula a ≤ bound := by simp only [encodeNFormula] at hb; omega
    have hlb : encodeNFormula b ≤ bound := by simp only [encodeNFormula] at hb; omega
    have hv := (formulaSubstitutionStep_encode i n v _).1 (h _ hb)
    simpa only [formulaSubstitutionNode, ha hla, hb' hlb, substituteNFormula, encodeNFormula] using hv
  | neg a ha =>
    have hla : encodeNFormula a ≤ bound := by simp only [encodeNFormula] at hb; omega
    have hv := (formulaSubstitutionStep_encode i n v _).1 (h _ hb)
    simpa only [formulaSubstitutionNode, ha hla, substituteNFormula, encodeNFormula] using hv
  | existsReg j a ha =>
    have hr := Nat.right_le_pair j (encodeNFormula a)
    have hla : encodeNFormula a ≤ bound := by simp only [encodeNFormula] at hb; omega
    have hv := (formulaSubstitutionStep_encode i n v _).1 (h _ hb)
    by_cases hj : j = i <;>
      simpa [formulaSubstitutionNode, substituteNFormula, hj, encodeNFormula, ha hla] using hv

theorem formulaSubstitutionStep_agrees (i n input : ℕ) (v w : ℕ → ℕ)
    (h : FormulaSubstitutionStep i n v input) (heq : ∀ j ≤ input, v j = w j) :
    FormulaSubstitutionStep i n w input := by
  have hi := heq input le_rfl
  rcases h with ⟨e, hk, hv⟩ | ⟨a, b, hk, hv⟩ | ⟨a, b, hk, hv⟩ |
    ⟨a, hk, hv⟩ | ⟨j, a, hk, hv⟩
  · exact .inl ⟨e, hk, hi.symm.trans hv⟩
  · have hl := Nat.left_le_pair a b
    have hr := Nat.right_le_pair a b
    exact .inr (.inl ⟨a, b, hk, by simpa only [hi, heq a (by omega), heq b (by omega)] using hv⟩)
  · have hl := Nat.left_le_pair a b
    have hr := Nat.right_le_pair a b
    exact .inr (.inr (.inl ⟨a, b, hk, by simpa only [hi, heq a (by omega), heq b (by omega)] using hv⟩))
  · exact .inr (.inr (.inr (.inl ⟨a, hk, by simpa only [hi, heq a (by omega)] using hv⟩)))
  · have hr := Nat.right_le_pair j a
    exact .inr (.inr (.inr (.inr ⟨j, a, hk, by simpa only [hi, heq a (by omega)] using hv⟩)))

def FormulaSubstitutionTrace (i n bound code : ℕ) : Prop :=
  ∀ input ≤ bound, FormulaSubstitutionStep i n (Nat.beta code) input

theorem formulaSubstitutionTrace_exists (i n bound : ℕ) :
    ∃ code, FormulaSubstitutionTrace i n bound code := by
  let entries := List.ofFn (fun j : Fin (bound + 1) => formulaSubstitutionValue i n j)
  obtain ⟨code, hcode⟩ := traceSequence_exists entries
  have hv (j : ℕ) (hj : j ≤ bound) :
      formulaSubstitutionValue i n j = Nat.beta code j := by
    have hj' : j < entries.length := by simp [entries]; omega
    simpa only [entries, Fin.getElem_fin, List.getElem_ofFn] using (hcode ⟨j, hj'⟩).symm
  exact ⟨code, fun input hi => formulaSubstitutionStep_agrees i n input _ _
    (formulaSubstitutionValue_step i n input) (fun j hj => hv j (hj.trans hi))⟩

theorem formulaSubstitutionTrace_iff_value (i n input output : ℕ) :
    (∃ code, FormulaSubstitutionTrace i n input code ∧ Nat.beta code input = output) ↔
      output = formulaSubstitutionValue i n input := by
  obtain ⟨φ, rfl⟩ := encodeNFormula_surjective input
  rw [formulaSubstitutionValue_encode]
  constructor
  · rintro ⟨code, h, hout⟩
    exact hout.symm.trans (formulaSubstitutionSteps_sound i n φ _ _ h le_rfl)
  · intro hout
    obtain ⟨code, h⟩ := formulaSubstitutionTrace_exists i n (encodeNFormula φ)
    exact ⟨code, h, (formulaSubstitutionSteps_sound i n φ _ _ h le_rfl).trans hout.symm⟩

def formulaEquationSubstitutionCall : NFormula :=
  .existsReg 2 (.conj (.equal (.ref 2) (.ref 7))
    (.existsReg 3 (.conj (.equal (.ref 3) (.ref 8)) numericalEquationSubstitutionFormula)))

theorem number_formulaEquationSubstitutionCall (ρ : ℕ → ℕ) :
    numberFormula ρ formulaEquationSubstitutionCall ↔
      ρ 8 = equationSubstitutionValue (ρ 0) (4 * ρ 1) (ρ 7) := by
  simp only [formulaEquationSubstitutionCall, numberFormula,
    number_numericalEquationSubstitutionFormula, numericalSubstitutionCode_iff_traceValue,
    encodeATerm, evalNumber]
  simp

def binaryFormulaSubstitutionFormula (tag : ℕ) : NFormula :=
  .existsReg 7 (.existsReg 8 (.existsReg 9 (.existsReg 10 (.existsReg 11 (.existsReg 12
    (.conj (pairFormula (.ref 7) (.ref 8) (.ref 11))
    (.conj (betaFormula (.ref 4) (.ref 7) (.ref 9))
    (.conj (betaFormula (.ref 4) (.ref 8) (.ref 10))
    (.conj (pairFormula (.ref 9) (.ref 10) (.ref 12))
    (.conj (.equal (.ref 5) (.plus (.times (.lit 5) (.ref 11)) (.lit tag)))
      (.equal (.ref 6) (.plus (.times (.lit 5) (.ref 12)) (.lit tag)))))))))))))

theorem number_binaryFormulaSubstitutionFormula (ρ : ℕ → ℕ) (tag : ℕ) :
    numberFormula ρ (binaryFormulaSubstitutionFormula tag) ↔
      ∃ a b, ρ 5 = 5 * Nat.pair a b + tag ∧
        ρ 6 = 5 * Nat.pair (Nat.beta (ρ 4) a) (Nat.beta (ρ 4) b) + tag := by
  simp only [binaryFormulaSubstitutionFormula, numberFormula, number_pairFormula,
    number_betaFormula, evalNumber]
  simp

def negationSubstitutionFormula : NFormula :=
  .existsReg 7 (.existsReg 8
    (.conj (.equal (.ref 5) (.plus (.times (.lit 5) (.ref 7)) (.lit 3)))
      (.conj (betaFormula (.ref 4) (.ref 7) (.ref 8))
        (.equal (.ref 6) (.plus (.times (.lit 5) (.ref 8)) (.lit 3))))))

theorem number_negationSubstitutionFormula (ρ : ℕ → ℕ) :
    numberFormula ρ negationSubstitutionFormula ↔
      ∃ a, ρ 5 = 5 * a + 3 ∧ ρ 6 = 5 * Nat.beta (ρ 4) a + 3 := by
  simp only [negationSubstitutionFormula, numberFormula, number_betaFormula, evalNumber]
  simp

def binderSubstitutionFormula : NFormula :=
  .existsReg 7 (.existsReg 8 (.existsReg 10
    (.conj (pairFormula (.ref 7) (.ref 8) (.ref 10))
      (.conj (.equal (.ref 5) (.plus (.times (.lit 5) (.ref 10)) (.lit 4)))
        (.disj (.conj (.equal (.ref 7) (.ref 0)) (.equal (.ref 6) (.ref 5)))
          (.conj (.neg (.equal (.ref 7) (.ref 0)))
            (.existsReg 9 (.existsReg 11
              (.conj (betaFormula (.ref 4) (.ref 8) (.ref 9))
                (.conj (pairFormula (.ref 7) (.ref 9) (.ref 11))
                  (.equal (.ref 6) (.plus (.times (.lit 5) (.ref 11)) (.lit 4)))))))))))))

theorem number_binderSubstitutionFormula (ρ : ℕ → ℕ) :
    numberFormula ρ binderSubstitutionFormula ↔
      ∃ j a, ρ 5 = 5 * Nat.pair j a + 4 ∧
        ρ 6 = if j = ρ 0 then ρ 5 else 5 * Nat.pair j (Nat.beta (ρ 4) a) + 4 := by
  simp only [binderSubstitutionFormula, numberFormula, number_pairFormula,
    number_betaFormula, evalNumber]
  simp only [Function.update_apply]
  norm_num only
  simp only [if_false, if_true, exists_eq_left]
  apply exists_congr
  intro j
  apply exists_congr
  intro a
  by_cases h : j = ρ 0 <;> simp [h]

def formulaSubstitutionRowFormula : NFormula :=
  .existsReg 6 (.conj (betaFormula (.ref 4) (.ref 5) (.ref 6))
    (.disj
      (.existsReg 7 (.existsReg 8
        (.conj (.equal (.ref 5) (.times (.lit 5) (.ref 7)))
          (.conj (.equal (.ref 6) (.times (.lit 5) (.ref 8))) formulaEquationSubstitutionCall))))
      (.disj (binaryFormulaSubstitutionFormula 1)
        (.disj (binaryFormulaSubstitutionFormula 2)
          (.disj negationSubstitutionFormula binderSubstitutionFormula)))))

theorem number_formulaSubstitutionRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ formulaSubstitutionRowFormula ↔
      FormulaSubstitutionStep (ρ 0) (ρ 1) (Nat.beta (ρ 4)) (ρ 5) := by
  simp only [formulaSubstitutionRowFormula, numberFormula, number_betaFormula,
    number_formulaEquationSubstitutionCall, number_binaryFormulaSubstitutionFormula,
    number_negationSubstitutionFormula, number_binderSubstitutionFormula, evalNumber]
  simp [FormulaSubstitutionStep]

def formulaSubstitutionTraceFormula : NFormula :=
  .existsReg 4 (.conj (betaFormula (.ref 4) (.ref 2) (.ref 3))
    (.neg (.existsReg 5 (.conj (.neg (lessFormula (.ref 2) (.ref 5)))
      (.neg formulaSubstitutionRowFormula)))))

theorem number_formulaSubstitutionTraceFormula (ρ : ℕ → ℕ) :
    numberFormula ρ formulaSubstitutionTraceFormula ↔
      ρ 3 = formulaSubstitutionValue (ρ 0) (ρ 1) (ρ 2) := by
  simp only [formulaSubstitutionTraceFormula, numberFormula, number_betaFormula,
    number_lessFormula, number_formulaSubstitutionRowFormula, evalNumber]
  simp only [Function.update_apply]
  norm_num only
  simp only [if_false, if_true, not_exists, not_and, not_not, not_lt]
  have h := formulaSubstitutionTrace_iff_value (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  simpa only [FormulaSubstitutionTrace, and_comm, eq_comm] using h

end Drk.Logicality.NativeArithmetic
