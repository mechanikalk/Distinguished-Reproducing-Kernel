import Drk.Papers.Logicality.TraceSequence
import Drk.Papers.Logicality.CheckerClauses

/-! Uniform arithmetic trace formulas for the existing recursive closed-term
checker. The table records failure as zero and a successful numeral n as n+1,
so reference terms and failed subcalculations are represented, not excluded. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Total numeric code for the existing optional calculation result. -/
def closedResultCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

/-- Total branch calculation on optional-result codes. -/
def closedCombine (mul : Bool) (x y : ℕ) : ℕ :=
  if x = 0 ∨ y = 0 then 0 else
    (if mul then (x - 1) * (y - 1) else (x - 1) + (y - 1)) + 1

/-- Expanded arithmetic graph of a binary calculation on optional-result codes.
The quantified predecessor registers are chosen fresh for all three terms. -/
def closedCombineFormula (mul : Bool) (x y z : ATerm) : NFormula :=
  let k := max (max (referenceBound x) (referenceBound y)) (referenceBound z)
  .disj
    (.conj (.disj (.equal x (.lit 0)) (.equal y (.lit 0))) (.equal z (.lit 0)))
    (.existsReg k (.existsReg (k + 1)
      (.conj (.equal x (.plus (.ref k) (.lit 1)))
        (.conj (.equal y (.plus (.ref (k + 1)) (.lit 1)))
          (.equal z (.plus (if mul then .times (.ref k) (.ref (k + 1))
            else .plus (.ref k) (.ref (k + 1))) (.lit 1)))))))

theorem number_closedCombineFormula (ρ : ℕ → ℕ) (mul : Bool) (x y z : ATerm) :
    numberFormula ρ (closedCombineFormula mul x y z) ↔
      evalNumber ρ z = closedCombine mul (evalNumber ρ x) (evalNumber ρ y) := by
  let k := max (max (referenceBound x) (referenceBound y)) (referenceBound z)
  have hx : referenceBound x ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hy : referenceBound y ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hz : referenceBound z ≤ k := le_max_right _ _
  have fresh (a : ATerm) (ha : referenceBound a ≤ k) (m n : ℕ) :
      evalNumber (Function.update (Function.update ρ k m) (k + 1) n) a = evalNumber ρ a := by
    rw [evalNumber_update_fresh _ a (k + 1) n (by omega),
      evalNumber_update_fresh ρ a k m ha]
  change ((_ ∨ _) ∧ _ ∨ ∃ m n, numberFormula
    (Function.update (Function.update ρ k m) (k + 1) n)
    (.conj (.equal x (.plus (.ref k) (.lit 1)))
      (.conj (.equal y (.plus (.ref (k + 1)) (.lit 1)))
        (.equal z (.plus (if mul then .times (.ref k) (.ref (k + 1))
          else .plus (.ref k) (.ref (k + 1))) (.lit 1)))))) ↔ _
  cases mul <;>
    simp only [numberFormula, fresh x hx, fresh y hy, fresh z hz, evalNumber,
      Bool.false_eq_true, ↓reduceIte, Function.update_apply,
      show k ≠ k + 1 by omega]
  all_goals
    by_cases hzero : evalNumber ρ x = 0 ∨ evalNumber ρ y = 0
    · simp only [closedCombine, hzero, ↓reduceIte, true_and]
      constructor
      · rintro (h | ⟨m, n, hm, hn, _⟩)
        · exact h
        · rcases hzero with hzero | hzero <;> omega
      · exact Or.inl
    · have hxpos : 0 < evalNumber ρ x := by omega
      have hypos : 0 < evalNumber ρ y := by omega
      simp only [closedCombine, hzero, ↓reduceIte, false_and, false_or]
      constructor
      · rintro ⟨m, n, hm, hn, hz⟩
        simpa only [hm, hn, Nat.add_sub_cancel] using hz
      · intro hz
        exact ⟨evalNumber ρ x - 1, evalNumber ρ y - 1, by omega, by omega, hz⟩

/-- The exact existing recursive calculation, as a total result code on raw term
codes. All term codes decode by the prior theorem, not a new premise. -/
def closedEvaluationCode (code : ℕ) : ℕ :=
  closedResultCode ((decodeATerm code).bind closedValue)

theorem closedEvaluationCode_encode (a : ATerm) :
    closedEvaluationCode (encodeATerm a) = closedResultCode (closedValue a) := by
  simp only [closedEvaluationCode, decode_encodeATerm, Option.bind_some]

theorem closedResultCode_plus (a b : ATerm) :
    closedResultCode (closedValue (.plus a b)) =
      closedCombine false (closedResultCode (closedValue a)) (closedResultCode (closedValue b)) := by
  cases ha : closedValue a <;> cases hb : closedValue b <;>
    simp [closedValue, ha, hb, closedResultCode, closedCombine]

theorem closedResultCode_times (a b : ATerm) :
    closedResultCode (closedValue (.times a b)) =
      closedCombine true (closedResultCode (closedValue a)) (closedResultCode (closedValue b)) := by
  cases ha : closedValue a <;> cases hb : closedValue b <;>
    simp [closedValue, ha, hb, closedResultCode, closedCombine]

/-- Mathematical specification of one table row, expanded by the formula below.
This relation is never used as a formula atom. -/
def ClosedEvaluationRow (table code : ℕ) : Prop :=
  (∃ n, code = 4 * n ∧ Nat.beta table code = n + 1) ∨
  (∃ n, code = 4 * n + 1 ∧ Nat.beta table code = 0) ∨
  (∃ a b, code = 4 * Nat.pair a b + 2 ∧
    Nat.beta table code = closedCombine false (Nat.beta table a) (Nat.beta table b)) ∨
  (∃ a b, code = 4 * Nat.pair a b + 3 ∧
    Nat.beta table code = closedCombine true (Nat.beta table a) (Nat.beta table b))

/-- Registers 2 and 3 contain the beta table and row index. Registers 4 through 9
are bound local arithmetic data; their values carry no extra premises. -/
def closedEvaluationRowFormula : NFormula :=
  .existsReg 4 (.existsReg 9
    (.conj (betaFormula (.ref 2) (.ref 3) (.ref 9))
      (.disj
        (.conj (.equal (.ref 3) (.times (.lit 4) (.ref 4)))
          (.equal (.ref 9) (.plus (.ref 4) (.lit 1))))
        (.disj
          (.conj (.equal (.ref 3) (.plus (.times (.lit 4) (.ref 4)) (.lit 1)))
            (.equal (.ref 9) (.lit 0)))
          (.existsReg 5 (.existsReg 6 (.existsReg 7 (.existsReg 8
            (.conj (pairFormula (.ref 5) (.ref 6) (.ref 4))
              (.conj (betaFormula (.ref 2) (.ref 5) (.ref 7))
                (.conj (betaFormula (.ref 2) (.ref 6) (.ref 8))
                  (.disj
                    (.conj (.equal (.ref 3) (.plus (.times (.lit 4) (.ref 4)) (.lit 2)))
                      (closedCombineFormula false (.ref 7) (.ref 8) (.ref 9)))
                    (.conj (.equal (.ref 3) (.plus (.times (.lit 4) (.ref 4)) (.lit 3)))
                      (closedCombineFormula true (.ref 7) (.ref 8) (.ref 9)))))))))))))))

theorem number_closedEvaluationRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ closedEvaluationRowFormula ↔ ClosedEvaluationRow (ρ 2) (ρ 3) := by
  simp only [closedEvaluationRowFormula, numberFormula, number_betaFormula,
    number_pairFormula, number_closedCombineFormula, evalNumber]
  simp only [Function.update_apply]
  simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 9 by decide,
    show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 6 by decide,
    show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 8 by decide,
    show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 9 by decide,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 6 by decide,
    show (3 : ℕ) ≠ 7 by decide, show (3 : ℕ) ≠ 8 by decide,
    show (4 : ℕ) ≠ 9 by decide, show (4 : ℕ) ≠ 5 by decide,
    show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 7 by decide,
    show (4 : ℕ) ≠ 8 by decide, show (5 : ℕ) ≠ 6 by decide,
    show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 8 by decide,
    show (6 : ℕ) ≠ 7 by decide, show (6 : ℕ) ≠ 8 by decide,
    show (7 : ℕ) ≠ 8 by decide, show (9 : ℕ) ≠ 5 by decide,
    show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 7 by decide,
    show (9 : ℕ) ≠ 8 by decide, if_false, if_true]
  simp only [exists_eq_left]
  unfold ClosedEvaluationRow
  constructor
  · rintro ⟨q, h | h | ⟨a, b, x, y, hpair, hx, hy, h | h⟩⟩
    · exact Or.inl ⟨q, h⟩
    · exact Or.inr (Or.inl ⟨q, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, by simpa only [hpair, hx, hy] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, by simpa only [hpair, hx, hy] using h⟩))
  · rintro (⟨q, h⟩ | ⟨q, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩)
    · exact ⟨q, Or.inl h⟩
    · exact ⟨q, Or.inr (Or.inl h)⟩
    · exact ⟨Nat.pair a b, Or.inr (Or.inr ⟨a, b, Nat.beta (ρ 2) a, Nat.beta (ρ 2) b, rfl, rfl, rfl, Or.inl h⟩)⟩
    · exact ⟨Nat.pair a b, Or.inr (Or.inr ⟨a, b, Nat.beta (ρ 2) a, Nat.beta (ρ 2) b, rfl, rfl, rfl, Or.inr h⟩)⟩


theorem closedEvaluationRow_lit (table n : ℕ) :
    ClosedEvaluationRow table (encodeATerm (.lit n)) ↔
      Nat.beta table (encodeATerm (.lit n)) = n + 1 := by
  simp only [ClosedEvaluationRow, encodeATerm]
  constructor
  · rintro (⟨m, hm, hv⟩ | ⟨m, hm, _⟩ | ⟨a, b, hm, _⟩ | ⟨a, b, hm, _⟩)
    · have : m = n := by omega
      simpa only [this] using hv
    all_goals omega
  · intro h
    exact Or.inl ⟨n, rfl, h⟩

theorem closedEvaluationRow_ref (table n : ℕ) :
    ClosedEvaluationRow table (encodeATerm (.ref n)) ↔
      Nat.beta table (encodeATerm (.ref n)) = 0 := by
  simp only [ClosedEvaluationRow, encodeATerm]
  constructor
  · rintro (⟨m, hm, _⟩ | ⟨m, hm, hv⟩ | ⟨a, b, hm, _⟩ | ⟨a, b, hm, _⟩)
    · omega
    · exact hv
    all_goals omega
  · intro h
    exact Or.inr (Or.inl ⟨n, rfl, h⟩)

theorem closedEvaluationRow_plus (table : ℕ) (a b : ATerm) :
    ClosedEvaluationRow table (encodeATerm (.plus a b)) ↔
      Nat.beta table (encodeATerm (.plus a b)) =
        closedCombine false (Nat.beta table (encodeATerm a)) (Nat.beta table (encodeATerm b)) := by
  simp only [ClosedEvaluationRow, encodeATerm]
  constructor
  · rintro (⟨m, hm, _⟩ | ⟨m, hm, _⟩ | ⟨x, y, hm, hv⟩ | ⟨x, y, hm, _⟩)
    · omega
    · omega
    · have hp : Nat.pair (encodeATerm a) (encodeATerm b) = Nat.pair x y := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp
      exact hv
    · omega
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨encodeATerm a, encodeATerm b, rfl, h⟩))

theorem closedEvaluationRow_times (table : ℕ) (a b : ATerm) :
    ClosedEvaluationRow table (encodeATerm (.times a b)) ↔
      Nat.beta table (encodeATerm (.times a b)) =
        closedCombine true (Nat.beta table (encodeATerm a)) (Nat.beta table (encodeATerm b)) := by
  simp only [ClosedEvaluationRow, encodeATerm]
  constructor
  · rintro (⟨m, hm, _⟩ | ⟨m, hm, _⟩ | ⟨x, y, hm, _⟩ | ⟨x, y, hm, hv⟩)
    · omega
    · omega
    · omega
    · have hp : Nat.pair (encodeATerm a) (encodeATerm b) = Nat.pair x y := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp
      exact hv
  · intro h
    exact Or.inr (Or.inr (Or.inr ⟨encodeATerm a, encodeATerm b, rfl, h⟩))


/-- Every row through the supplied input bound obeys the expanded recursion. -/
def ClosedEvaluationTable (table bound : ℕ) : Prop :=
  ∀ code, code ≤ bound → ClosedEvaluationRow table code

/-- One fixed formula, independent of the input size. Its bounded universal is
expanded using negation and existence, and its table lookup is the beta formula. -/
def closedEvaluationFormula : NFormula :=
  .existsReg 2 (.conj (betaFormula (.ref 2) (.ref 0) (.ref 1))
    (.neg (.existsReg 3 (.conj (.neg (lessFormula (.ref 0) (.ref 3)))
      (.neg closedEvaluationRowFormula)))))

theorem number_closedEvaluationFormula_table (ρ : ℕ → ℕ) :
    numberFormula ρ closedEvaluationFormula ↔
      ∃ table, ρ 1 = Nat.beta table (ρ 0) ∧ ClosedEvaluationTable table (ρ 0) := by
  simp only [closedEvaluationFormula, numberFormula, number_betaFormula,
    number_lessFormula, number_closedEvaluationRowFormula, evalNumber,
    Function.update_apply]
  simp only [show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
    show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide,
    if_false, if_true, not_exists, not_and, not_not]
  simp only [ClosedEvaluationTable, Nat.not_lt]

/-- The bounded table determines the result of the ACTUAL existing recursive
calculation. Children are bounded because the existing term codes exceed them. -/
theorem closedEvaluationTable_correct (table bound : ℕ)
    (h : ClosedEvaluationTable table bound) (a : ATerm)
    (ha : encodeATerm a ≤ bound) :
    Nat.beta table (encodeATerm a) = closedResultCode (closedValue a) := by
  induction a with
  | lit n => exact (closedEvaluationRow_lit table n).1 (h _ ha)
  | ref n => exact (closedEvaluationRow_ref table n).1 (h _ ha)
  | plus a b ia ib =>
    have hl : encodeATerm a ≤ bound := by
      have := Nat.left_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at ha
      omega
    have hr : encodeATerm b ≤ bound := by
      have := Nat.right_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at ha
      omega
    rw [(closedEvaluationRow_plus table a b).1 (h _ ha), ia hl, ib hr,
      closedResultCode_plus]
  | times a b ia ib =>
    have hl : encodeATerm a ≤ bound := by
      have := Nat.left_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at ha
      omega
    have hr : encodeATerm b ≤ bound := by
      have := Nat.right_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at ha
      omega
    rw [(closedEvaluationRow_times table a b).1 (h _ ha), ia hl, ib hr,
      closedResultCode_times]

/-- Any raw term code is covered: no well-formedness or canonicality assumption
is added to the uniform arithmetic graph. -/
theorem closedEvaluationTable_correct_raw (table bound : ℕ)
    (h : ClosedEvaluationTable table bound) (code : ℕ) (hc : code ≤ bound) :
    Nat.beta table code = closedEvaluationCode code := by
  obtain ⟨a, rfl⟩ := encodeATerm_surjective code
  rw [closedEvaluationCode_encode]
  exact closedEvaluationTable_correct table bound h a hc

/-- Every input bound has a concrete finite beta-coded calculation table. This
uses the constructive sequence-coding theorem, not an existence premise. -/
theorem closedEvaluationTable_exists (bound : ℕ) :
    ∃ table, ClosedEvaluationTable table bound := by
  let values := List.ofFn (fun i : Fin (bound + 1) => closedEvaluationCode i)
  let table := traceSequenceCode values
  have lookup (code : ℕ) (hc : code ≤ bound) : Nat.beta table code = closedEvaluationCode code := by
    have hi : code < values.length := by simpa [values] using Nat.lt_succ_of_le hc
    calc
      Nat.beta table code = values[code] := traceSequenceCode_lookup values ⟨code, hi⟩
      _ = closedEvaluationCode code := by simp only [values, List.getElem_ofFn]
  refine ⟨table, ?_⟩
  intro code hc
  obtain ⟨a, rfl⟩ := encodeATerm_surjective code
  cases a with
  | lit n =>
    rw [closedEvaluationRow_lit, lookup _ hc, closedEvaluationCode_encode]
    rfl
  | ref n =>
    rw [closedEvaluationRow_ref, lookup _ hc, closedEvaluationCode_encode]
    rfl
  | plus a b =>
    have hl : encodeATerm a ≤ bound := by
      have := Nat.left_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at hc
      omega
    have hr : encodeATerm b ≤ bound := by
      have := Nat.right_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at hc
      omega
    rw [closedEvaluationRow_plus, lookup _ hc, lookup _ hl, lookup _ hr,
      closedEvaluationCode_encode, closedEvaluationCode_encode, closedEvaluationCode_encode]
    exact closedResultCode_plus a b
  | times a b =>
    have hl : encodeATerm a ≤ bound := by
      have := Nat.left_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at hc
      omega
    have hr : encodeATerm b ≤ bound := by
      have := Nat.right_le_pair (encodeATerm a) (encodeATerm b)
      simp only [encodeATerm] at hc
      omega
    rw [closedEvaluationRow_times, lookup _ hc, lookup _ hl, lookup _ hr,
      closedEvaluationCode_encode, closedEvaluationCode_encode, closedEvaluationCode_encode]
    exact closedResultCode_times a b

/-- Uniform arithmetic graph correctness in BOTH directions on all raw inputs.
The formula itself contains no evaluation, checker or recursive-relation atom. -/
theorem number_closedEvaluationFormula (ρ : ℕ → ℕ) :
    numberFormula ρ closedEvaluationFormula ↔ ρ 1 = closedEvaluationCode (ρ 0) := by
  rw [number_closedEvaluationFormula_table]
  constructor
  · rintro ⟨table, hr, ht⟩
    exact hr.trans (closedEvaluationTable_correct_raw table (ρ 0) ht (ρ 0) le_rfl)
  · intro h
    obtain ⟨table, ht⟩ := closedEvaluationTable_exists (ρ 0)
    exact ⟨table, h.trans (closedEvaluationTable_correct_raw table (ρ 0) ht (ρ 0) le_rfl).symm, ht⟩

/-- Positive formula outputs are exactly successful calculations of the existing
checker; zero outputs also correctly represent failed calculations. -/
theorem closedEvaluationFormula_some (ρ : ℕ → ℕ) (a : ATerm) (n : ℕ)
    (ha : ρ 0 = encodeATerm a) (hn : ρ 1 = n + 1) :
    numberFormula ρ closedEvaluationFormula ↔ closedValue a = some n := by
  rw [number_closedEvaluationFormula, ha, hn, closedEvaluationCode_encode]
  cases h : closedValue a <;> simp [closedResultCode, eq_comm]

noncomputable section

/-- Native interpretation comes from the unchanged full prepared state. -/
theorem native_closedEvaluationFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) closedEvaluationFormula ↔
      ρ 1 = closedEvaluationCode (ρ 0) :=
  (nativeFormula_prepare s ρ _).trans (number_closedEvaluationFormula ρ)

/-- The exact recursive calculation graph retains complete reproductive
witnesses at both full-state endpoints. -/
theorem closedEvaluationFormula_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : ρ 1 = closedEvaluationCode (ρ 0)) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) closedEvaluationFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) closedEvaluationFormula :=
  preparedFormula_reproduction s hs ρ _ ((number_closedEvaluationFormula ρ).2 h)

end
end Drk.Logicality.NativeArithmetic
