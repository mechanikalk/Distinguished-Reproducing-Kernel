import Drk.Papers.Logicality.SubstitutionTrace

/-! Uniform arithmetic graphs for substitution into BOTH sides of the existing
equation coding. General term replacement is represented first; numerical
substitution is then proved equivalent to the existing executable code operation.
Every trace call expands into the fixed arithmetic formula already proved for
terms. No substitution atom, new admission premise or semantic model is supplied.
This is equation substitution, not quantified-formula substitution or a logical
diagonal fixed point. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- The paired result of the existing term substitution on the two actual
equation components. All natural numbers are existing canonical equation codes. -/
def equationSubstitutionValue (i replacement input : ℕ) : ℕ :=
  Nat.pair
    (termSubstitutionValue i replacement input.unpair.1)
    (termSubstitutionValue i replacement input.unpair.2)

theorem equationSubstitutionValue_encode (i : ℕ) (a : ATerm) (e : Equation) :
    equationSubstitutionValue i (encodeATerm a) (encodeEquation e) =
      encodeEquation (substituteEquation i a e) := by
  simp only [equationSubstitutionValue, encodeEquation, Nat.unpair_pair,
    termSubstitutionValue_encode, substituteEquation]

/-- A term trace call with input/output copied from fixed surrounding registers.
The copied registers are bound before the trace's own local registers are used. -/
def equationLeftSubstitutionFormula : NFormula :=
  .existsReg 2 (.conj (.equal (.ref 2) (.ref 4))
    (.existsReg 3 (.conj (.equal (.ref 3) (.ref 6)) substitutionTraceFormula)))

def equationRightSubstitutionFormula : NFormula :=
  .existsReg 2 (.conj (.equal (.ref 2) (.ref 5))
    (.existsReg 3 (.conj (.equal (.ref 3) (.ref 7)) substitutionTraceFormula)))

theorem number_equationLeftSubstitutionFormula (ρ : ℕ → ℕ) :
    numberFormula ρ equationLeftSubstitutionFormula ↔
      ρ 6 = termSubstitutionValue (ρ 0) (ρ 1) (ρ 4) := by
  simp only [equationLeftSubstitutionFormula, numberFormula,
    number_substitutionTraceFormula, evalNumber]
  simp

theorem number_equationRightSubstitutionFormula (ρ : ℕ → ℕ) :
    numberFormula ρ equationRightSubstitutionFormula ↔
      ρ 7 = termSubstitutionValue (ρ 0) (ρ 1) (ρ 5) := by
  simp only [equationRightSubstitutionFormula, numberFormula,
    number_substitutionTraceFormula, evalNumber]
  simp

/-- Registers 0,1,2,3 are index, replacement-term code, input-equation code and
output-equation code. Four local registers expose the two actual pairings. Each
component trace has its own scope and cannot overwrite its sibling's inputs. -/
def equationSubstitutionTraceFormula : NFormula :=
  .existsReg 4 (.existsReg 5 (.existsReg 6 (.existsReg 7
    (.conj (pairFormula (.ref 4) (.ref 5) (.ref 2))
      (.conj (pairFormula (.ref 6) (.ref 7) (.ref 3))
        (.conj equationLeftSubstitutionFormula equationRightSubstitutionFormula))))))

theorem number_equationSubstitutionTraceFormula (ρ : ℕ → ℕ) :
    numberFormula ρ equationSubstitutionTraceFormula ↔
      ρ 3 = equationSubstitutionValue (ρ 0) (ρ 1) (ρ 2) := by
  simp only [equationSubstitutionTraceFormula, numberFormula, number_pairFormula,
    number_equationLeftSubstitutionFormula, number_equationRightSubstitutionFormula,
    evalNumber]
  simp only [Function.update_apply]
  simp only [show (0 : ℕ) ≠ 7 by decide, show (0 : ℕ) ≠ 6 by decide,
    show (0 : ℕ) ≠ 5 by decide, show (0 : ℕ) ≠ 4 by decide,
    show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 6 by decide,
    show (1 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 4 by decide,
    show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 6 by decide,
    show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (3 : ℕ) ≠ 7 by decide, show (3 : ℕ) ≠ 6 by decide,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 4 by decide,
    show (4 : ℕ) ≠ 7 by decide, show (4 : ℕ) ≠ 6 by decide,
    show (4 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 7 by decide,
    show (5 : ℕ) ≠ 6 by decide, show (6 : ℕ) ≠ 7 by decide,
    if_false, if_true]
  constructor
  · rintro ⟨a, b, c, d, hin, hout, hc, hd⟩
    simp only [equationSubstitutionValue, hin, Nat.unpair_pair]
    exact hout.trans (congrArg₂ Nat.pair hc hd)
  · intro h
    refine ⟨(ρ 2).unpair.1, (ρ 2).unpair.2,
      termSubstitutionValue (ρ 0) (ρ 1) (ρ 2).unpair.1,
      termSubstitutionValue (ρ 0) (ρ 1) (ρ 2).unpair.2,
      (Nat.pair_unpair _).symm, h, rfl, rfl⟩

/-- Exact source correspondence on all raw equation and replacement codes.
The decoded terms are recovered from the existing total coding, not supplied
as a well-formedness premise. -/
theorem equationSubstitutionTraceFormula_iff_decoded (ρ : ℕ → ℕ) :
    numberFormula ρ equationSubstitutionTraceFormula ↔
      ∃ a e, decodeATerm (ρ 1) = some a ∧ decodeEquation (ρ 2) = some e ∧
        ρ 3 = encodeEquation (substituteEquation (ρ 0) a e) := by
  rw [number_equationSubstitutionTraceFormula]
  obtain ⟨a, ha⟩ := encodeATerm_surjective (ρ 1)
  obtain ⟨e, he⟩ := encodeEquation_surjective (ρ 2)
  rw [← ha, ← he, equationSubstitutionValue_encode,
    decode_encodeATerm, decode_encodeEquation]
  simp only [Option.some.injEq]
  constructor
  · intro h
    exact ⟨a, e, rfl, rfl, h⟩
  · rintro ⟨_, _, rfl, rfl, h⟩
    exact h

/-- Compatibility with the previous executable numerical-substitution function
is derived for every raw equation code, not merely for pre-encoded examples. -/
theorem numericalSubstitutionCode_iff_traceValue (i n input output : ℕ) :
    numericalSubstitutionCode i input n = some output ↔
      output = equationSubstitutionValue i (encodeATerm (.lit n)) input := by
  obtain ⟨e, rfl⟩ := encodeEquation_surjective input
  rw [numericalSubstitutionCode_encode, equationSubstitutionValue_encode]
  simp only [Option.some.injEq, eq_comm]

/-- Numerical specialization: free register 1 supplies the numeral, whose term
code is calculated arithmetically before calling the general trace formula. -/
def numericalEquationSubstitutionFormula : NFormula :=
  .existsReg 8 (.conj (.equal (.ref 8) (.times (.lit 4) (.ref 1)))
    (.existsReg 1 (.conj (.equal (.ref 1) (.ref 8)) equationSubstitutionTraceFormula)))

theorem number_numericalEquationSubstitutionFormula (ρ : ℕ → ℕ) :
    numberFormula ρ numericalEquationSubstitutionFormula ↔
      numericalSubstitutionCode (ρ 0) (ρ 2) (ρ 1) = some (ρ 3) := by
  rw [numericalSubstitutionCode_iff_traceValue]
  simp only [numericalEquationSubstitutionFormula, numberFormula,
    number_equationSubstitutionTraceFormula, evalNumber, encodeATerm]
  simp

noncomputable section

-- Review role: MAIN | Logicality.NativeArithmetic.native_equationSubstitutionTraceFormula
theorem native_equationSubstitutionTraceFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) equationSubstitutionTraceFormula ↔
      ρ 3 = equationSubstitutionValue (ρ 0) (ρ 1) (ρ 2) :=
  (nativeFormula_prepare s ρ _).trans (number_equationSubstitutionTraceFormula ρ)

-- Review role: MAIN | Logicality.NativeArithmetic.native_numericalEquationSubstitutionFormula
theorem native_numericalEquationSubstitutionFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) numericalEquationSubstitutionFormula ↔
      numericalSubstitutionCode (ρ 0) (ρ 2) (ρ 1) = some (ρ 3) :=
  (nativeFormula_prepare s ρ _).trans (number_numericalEquationSubstitutionFormula ρ)

/-- The represented substitution graph has the existing complete reproductive
event, with all original sections retained at both endpoints. -/
theorem native_equationSubstitutionTrace_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : ρ 3 = equationSubstitutionValue (ρ 0) (ρ 1) (ρ 2)) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) equationSubstitutionTraceFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ)
      equationSubstitutionTraceFormula :=
  preparedFormula_reproduction s hs ρ _ ((number_equationSubstitutionTraceFormula ρ).2 h)

theorem native_numericalEquationSubstitution_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : numericalSubstitutionCode (ρ 0) (ρ 2) (ρ 1) = some (ρ 3)) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) numericalEquationSubstitutionFormula ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ)
      numericalEquationSubstitutionFormula :=
  preparedFormula_reproduction s hs ρ _ ((number_numericalEquationSubstitutionFormula ρ).2 h)

end
end Drk.Logicality.NativeArithmetic
