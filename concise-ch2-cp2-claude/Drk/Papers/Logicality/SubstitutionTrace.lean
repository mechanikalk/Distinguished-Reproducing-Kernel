import Drk.Papers.Logicality.TraceSequence
import Drk.Papers.Logicality.CheckerClauses

/-! A uniform finite arithmetic trace for GENERAL native term substitution.
The input bound controls table indices, never the size of output codes. All
recursive clauses are expanded in NFormula; no substitution/trace atom is added.
The numerical comparison is proved against the existing substituteA, then
interpreted in the unchanged full reproductive datum. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- The actual decoded substitution value, total for the existing term coding. -/
def termSubstitutionValue (i replacement input : ℕ) : ℕ :=
  match decodeATerm replacement, decodeATerm input with
  | some a, some b => encodeATerm (substituteA i a b)
  | _, _ => 0

theorem termSubstitutionValue_encode (i : ℕ) (a b : ATerm) :
    termSubstitutionValue i (encodeATerm a) (encodeATerm b) =
      encodeATerm (substituteA i a b) := by
  simp [termSubstitutionValue, decode_encodeATerm]

/-- Arithmetic row constraints; recursive reads are table entries, not calls to
substitution. This predicate is a specification expanded below into NFormula. -/
def SubstitutionStep (i replacement : ℕ) (values : ℕ → ℕ) (input : ℕ) : Prop :=
  (∃ n, input = 4 * n ∧ values input = input) ∨
  (∃ j, input = 4 * j + 1 ∧ values input = if j = i then replacement else input) ∨
  (∃ a b, input = 4 * Nat.pair a b + 2 ∧
    values input = 4 * Nat.pair (values a) (values b) + 2) ∨
  (∃ a b, input = 4 * Nat.pair a b + 3 ∧
    values input = 4 * Nat.pair (values a) (values b) + 3)

def substitutionNode (i replacement : ℕ) (values : ℕ → ℕ) : ATerm → ℕ
  | .lit n => 4 * n
  | .ref j => if j = i then replacement else 4 * j + 1
  | .plus a b => 4 * Nat.pair (values (encodeATerm a)) (values (encodeATerm b)) + 2
  | .times a b => 4 * Nat.pair (values (encodeATerm a)) (values (encodeATerm b)) + 3

theorem substitutionStep_encode (i replacement : ℕ) (values : ℕ → ℕ) (a : ATerm) :
    SubstitutionStep i replacement values (encodeATerm a) ↔
      values (encodeATerm a) = substitutionNode i replacement values a := by
  constructor
  · intro h
    cases a with
    | lit n =>
      rcases h with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩ | ⟨a, b, hk, hv⟩ | ⟨a, b, hk, hv⟩
      · exact hv
      all_goals simp only [encodeATerm] at hk; omega
    | ref j =>
      rcases h with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩ | ⟨a, b, hk, hv⟩ | ⟨a, b, hk, hv⟩
      · simp only [encodeATerm] at hk; omega
      · have hkj : k = j := by simp only [encodeATerm] at hk; omega
        subst k
        exact hv
      all_goals simp only [encodeATerm] at hk; omega
    | plus a b =>
      rcases h with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩
      · simp only [encodeATerm] at hk; omega
      · simp only [encodeATerm] at hk; omega
      · have hp : Nat.pair (encodeATerm a) (encodeATerm b) = Nat.pair c d := by
          simp only [encodeATerm] at hk; omega
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp
        exact hv
      · simp only [encodeATerm] at hk; omega
    | times a b =>
      rcases h with ⟨k, hk, hv⟩ | ⟨k, hk, hv⟩ | ⟨c, d, hk, hv⟩ | ⟨c, d, hk, hv⟩
      · simp only [encodeATerm] at hk; omega
      · simp only [encodeATerm] at hk; omega
      · simp only [encodeATerm] at hk; omega
      · have hp : Nat.pair (encodeATerm a) (encodeATerm b) = Nat.pair c d := by
          simp only [encodeATerm] at hk; omega
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp
        exact hv
  · intro h
    cases a with
    | lit n => exact .inl ⟨n, rfl, h⟩
    | ref j => exact .inr (.inl ⟨j, rfl, h⟩)
    | plus a b => exact .inr (.inr (.inl ⟨encodeATerm a, encodeATerm b, rfl, h⟩))
    | times a b => exact .inr (.inr (.inr ⟨encodeATerm a, encodeATerm b, rfl, h⟩))

theorem termSubstitutionValue_step (i replacement input : ℕ) :
    SubstitutionStep i replacement (termSubstitutionValue i replacement) input := by
  obtain ⟨a, rfl⟩ := encodeATerm_surjective replacement
  obtain ⟨b, rfl⟩ := encodeATerm_surjective input
  rw [substitutionStep_encode, termSubstitutionValue_encode]
  cases b with
  | lit n => rfl
  | ref j =>
    by_cases h : j = i <;>
      simp [substitutionNode, substituteA, h, encodeATerm]
  | plus b c | times b c =>
    simp only [termSubstitutionValue_encode, substitutionNode, substituteA, encodeATerm]

/-- Arbitrary table values satisfying all earlier rows must give the actual
substitution result. No semantic equality is used for syntax codes. -/
theorem substitutionSteps_sound (i : ℕ) (a b : ATerm) (values : ℕ → ℕ) (bound : ℕ)
    (h : ∀ c ≤ bound, SubstitutionStep i (encodeATerm a) values c)
    (hb : encodeATerm b ≤ bound) :
    values (encodeATerm b) = encodeATerm (substituteA i a b) := by
  induction b with
  | lit n => exact (substitutionStep_encode i _ values _).1 (h _ hb)
  | ref j =>
    have hv := (substitutionStep_encode i _ values (.ref j)).1 (h _ hb)
    by_cases hj : j = i <;> simpa [substitutionNode, substituteA, hj, encodeATerm] using hv
  | plus b c ihb ihc | times b c ihb ihc =>
    have hl := Nat.left_le_pair (encodeATerm b) (encodeATerm c)
    have hr := Nat.right_le_pair (encodeATerm b) (encodeATerm c)
    have hb' : encodeATerm b ≤ bound := by simp only [encodeATerm] at hb; omega
    have hc' : encodeATerm c ≤ bound := by simp only [encodeATerm] at hb; omega
    have hv := (substitutionStep_encode i _ values _).1 (h _ hb)
    simpa only [substitutionNode, ihb hb', ihc hc', substituteA, encodeATerm] using hv

/-- Every recursive table dependency is within its own input-code prefix. -/
theorem substitutionStep_agrees (i replacement input : ℕ) (f g : ℕ → ℕ)
    (h : SubstitutionStep i replacement f input) (heq : ∀ j ≤ input, f j = g j) :
    SubstitutionStep i replacement g input := by
  have hi := heq input le_rfl
  rcases h with ⟨n, hn, hv⟩ | ⟨j, hj, hv⟩ | ⟨a, b, hab, hv⟩ | ⟨a, b, hab, hv⟩
  · exact .inl ⟨n, hn, hi.symm.trans hv⟩
  · exact .inr (.inl ⟨j, hj, hi.symm.trans hv⟩)
  · have ha := Nat.left_le_pair a b
    have hb := Nat.right_le_pair a b
    have hea := heq a (by omega)
    have heb := heq b (by omega)
    exact .inr (.inr (.inl ⟨a, b, hab, by simpa only [hi, hea, heb] using hv⟩))
  · have ha := Nat.left_le_pair a b
    have hb := Nat.right_le_pair a b
    have hea := heq a (by omega)
    have heb := heq b (by omega)
    exact .inr (.inr (.inr ⟨a, b, hab, by simpa only [hi, hea, heb] using hv⟩))

def SubstitutionTrace (i replacement bound code : ℕ) : Prop :=
  ∀ input ≤ bound, SubstitutionStep i replacement (Nat.beta code) input

theorem substitutionTrace_exists (i replacement bound : ℕ) :
    ∃ code, SubstitutionTrace i replacement bound code := by
  let entries := List.ofFn (fun j : Fin (bound + 1) => termSubstitutionValue i replacement j)
  obtain ⟨code, hcode⟩ := traceSequence_exists entries
  have hv (j : ℕ) (hj : j ≤ bound) :
      termSubstitutionValue i replacement j = Nat.beta code j := by
    have hj' : j < entries.length := by simp [entries]; omega
    simpa only [entries, Fin.getElem_fin, List.getElem_ofFn] using (hcode ⟨j, hj'⟩).symm
  refine ⟨code, fun input hi => ?_⟩
  exact substitutionStep_agrees i replacement input _ _
    (termSubstitutionValue_step i replacement input) (fun j hj => hv j (hj.trans hi))

theorem substitutionTrace_iff_value (i replacement input output : ℕ) :
    (∃ code, SubstitutionTrace i replacement input code ∧ Nat.beta code input = output) ↔
      output = termSubstitutionValue i replacement input := by
  obtain ⟨a, rfl⟩ := encodeATerm_surjective replacement
  obtain ⟨b, rfl⟩ := encodeATerm_surjective input
  rw [termSubstitutionValue_encode]
  constructor
  · rintro ⟨code, h, hout⟩
    exact hout.symm.trans (substitutionSteps_sound i a b _ _ h le_rfl)
  · intro hout
    obtain ⟨code, h⟩ := substitutionTrace_exists i (encodeATerm a) (encodeATerm b)
    exact ⟨code, h, (substitutionSteps_sound i a b _ _ h le_rfl).trans hout.symm⟩

/-- Local binary clause. Registers 4,5,6 contain trace, input, output; 7--12
are local bound witnesses. beta/pair are expanded arithmetic macros. -/
def binarySubstitutionFormula (tag : ℕ) : NFormula :=
  .existsReg 7 (.existsReg 8 (.existsReg 9 (.existsReg 10 (.existsReg 11 (.existsReg 12
    (.conj (pairFormula (.ref 7) (.ref 8) (.ref 11))
    (.conj (betaFormula (.ref 4) (.ref 7) (.ref 9))
    (.conj (betaFormula (.ref 4) (.ref 8) (.ref 10))
    (.conj (pairFormula (.ref 9) (.ref 10) (.ref 12))
    (.conj (.equal (.ref 5) (.plus (.times (.lit 4) (.ref 11)) (.lit tag)))
      (.equal (.ref 6) (.plus (.times (.lit 4) (.ref 12)) (.lit tag)))))))))))))

theorem number_binarySubstitutionFormula (ρ : ℕ → ℕ) (tag : ℕ) :
    numberFormula ρ (binarySubstitutionFormula tag) ↔
      ∃ a b, ρ 5 = 4 * Nat.pair a b + tag ∧
        ρ 6 = 4 * Nat.pair (Nat.beta (ρ 4) a) (Nat.beta (ρ 4) b) + tag := by
  simp only [binarySubstitutionFormula, numberFormula, number_pairFormula,
    number_betaFormula, evalNumber]
  simp

/-- All four actual substitution clauses. Registers 0 and 1 remain the free
substitution index and arbitrary replacement TERM code. -/
def substitutionRowFormula : NFormula :=
  .existsReg 6 (.conj (betaFormula (.ref 4) (.ref 5) (.ref 6))
    (.disj
      (.existsReg 7 (.conj (.equal (.ref 5) (.times (.lit 4) (.ref 7)))
        (.equal (.ref 6) (.ref 5))))
      (.disj
        (.existsReg 7 (.conj (.equal (.ref 5) (.plus (.times (.lit 4) (.ref 7)) (.lit 1)))
          (.disj (.conj (.equal (.ref 7) (.ref 0)) (.equal (.ref 6) (.ref 1)))
            (.conj (.neg (.equal (.ref 7) (.ref 0))) (.equal (.ref 6) (.ref 5))))))
        (.disj (binarySubstitutionFormula 2) (binarySubstitutionFormula 3)))))

theorem number_substitutionRowFormula (ρ : ℕ → ℕ) :
    numberFormula ρ substitutionRowFormula ↔
      SubstitutionStep (ρ 0) (ρ 1) (Nat.beta (ρ 4)) (ρ 5) := by
  simp only [substitutionRowFormula, numberFormula, number_betaFormula,
    number_binarySubstitutionFormula, evalNumber]
  simp only [Function.update_apply]
  simp only [show (4 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 6 by decide,
    show (0 : ℕ) ≠ 7 by decide, show (0 : ℕ) ≠ 6 by decide,
    show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 6 by decide,
    show (5 : ℕ) ≠ 7 by decide, show (6 : ℕ) ≠ 7 by decide, if_false, if_true]
  simp only [exists_eq_left]
  unfold SubstitutionStep
  apply or_congr Iff.rfl
  apply or_congr ?_ Iff.rfl
  apply exists_congr
  intro j
  by_cases hj : j = ρ 0 <;> simp [hj]

/-- FIXED finite formula: bound input in register 2, output in 3. Bounded
universal row checking is expressed using negation and an existential. -/
def substitutionTraceFormula : NFormula :=
  .existsReg 4 (.conj (betaFormula (.ref 4) (.ref 2) (.ref 3))
    (.neg (.existsReg 5 (.conj (.neg (lessFormula (.ref 2) (.ref 5)))
      (.neg substitutionRowFormula)))))

theorem number_substitutionTraceFormula (ρ : ℕ → ℕ) :
    numberFormula ρ substitutionTraceFormula ↔
      ρ 3 = termSubstitutionValue (ρ 0) (ρ 1) (ρ 2) := by
  simp only [substitutionTraceFormula, numberFormula, number_betaFormula,
    number_lessFormula, number_substitutionRowFormula, evalNumber]
  simp only [Function.update_apply]
  simp only [show (0 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 4 by decide,
    show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide,
    show (0 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 5 by decide,
    show (2 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 5 by decide, if_false, if_true]
  simp only [not_exists, not_and, not_not, not_lt]
  have h := substitutionTrace_iff_value (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  simpa only [SubstitutionTrace, and_comm, eq_comm] using h

noncomputable section

-- Review role: MAIN | Logicality.NativeArithmetic.native_substitutionTraceFormula
theorem native_substitutionTraceFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) substitutionTraceFormula ↔
      ρ 3 = termSubstitutionValue (ρ 0) (ρ 1) (ρ 2) :=
  (nativeFormula_prepare s ρ _).trans (number_substitutionTraceFormula ρ)

theorem native_substitutionTrace_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : ρ 3 = termSubstitutionValue (ρ 0) (ρ 1) (ρ 2)) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) substitutionTraceFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) substitutionTraceFormula :=
  preparedFormula_reproduction s hs ρ _ ((number_substitutionTraceFormula ρ).2 h)

end
end Drk.Logicality.NativeArithmetic
