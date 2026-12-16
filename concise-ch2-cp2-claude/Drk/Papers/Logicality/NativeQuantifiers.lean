import Drk.Papers.Logicality.NativeExecution

/-! Quantifiers over the native numeral family, generated inside the existing
section carrier. Neither a model nor an arithmetic predicate is supplied as data.
The numerical comparison interpretation below is justified by a theorem for the
native interpretation and full prepared states, with all original content kept.
This is interpretation of formulas, not yet a proof calculus for quantified
arithmetic, a representability-in-that-calculus theorem, or a Godel fixed point. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations Drk.FPL.GlobalReturnSuccessor

/-- The least native family containing zero and closed under adding the actual
kernel origin section. This restricts quantification, not reproductive admission. -/
inductive GeneratedNumeral (compact : Bool) : sectionSpan compact → Prop
  | zero : GeneratedNumeral compact 0
  | succ {f} : GeneratedNumeral compact f → GeneratedNumeral compact (f + originSection compact)

theorem generatedNumeral_naturalSection (compact : Bool) (n : ℕ) :
    GeneratedNumeral compact (naturalSection compact n) := by
  induction n with
  | zero => rw [naturalSection_zero]; exact .zero
  | succ n ih => rw [naturalSection_succ]; exact .succ ih

theorem generatedNumeral_iff {compact : Bool} (f : sectionSpan compact) :
    GeneratedNumeral compact f ↔ ∃ n, f = naturalSection compact n := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, (naturalSection_zero compact).symm⟩
    | succ h ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, (naturalSection_succ compact n).symm⟩
  · rintro ⟨n, rfl⟩
    exact generatedNumeral_naturalSection compact n

theorem generatedNumeral_unique {compact : Bool} (f : sectionSpan compact)
    (h : GeneratedNumeral compact f) : ∃! n, f = naturalSection compact n := by
  obtain ⟨n, hn⟩ := (generatedNumeral_iff f).1 h
  exact ⟨n, hn, fun m hm => naturalSection_injective compact (hm.symm.trans hn)⟩

/-- Finite first-order syntax; arithmetic atoms use ONLY existing native terms
and equality. There are no checker, substitution, truth or provability atoms. -/
inductive NFormula where
  | equal (a b : ATerm)
  | conj (a b : NFormula)
  | disj (a b : NFormula)
  | neg (a : NFormula)
  | existsReg (i : ℕ) (body : NFormula)
  deriving DecidableEq, Repr

/-- Numerical specification used to prove the implementation correspondence. -/
def numberFormula (ρ : ℕ → ℕ) : NFormula → Prop
  | .equal a b => evalNumber ρ a = evalNumber ρ b
  | .conj a b => numberFormula ρ a ∧ numberFormula ρ b
  | .disj a b => numberFormula ρ a ∨ numberFormula ρ b
  | .neg a => ¬ numberFormula ρ a
  | .existsReg i body => ∃ n, numberFormula (Function.update ρ i n) body

noncomputable section

/-- Meanings are calculated in the complete native state. The binder ranges over
actual generated sections and writes only its bound register. -/
def NativeFormula (t : (executionDatum compact).State) : NFormula → Prop
  | .equal a b => ArithmeticHolds (registerView t) (a, b)
  | .conj a b => NativeFormula t a ∧ NativeFormula t b
  | .disj a b => NativeFormula t a ∨ NativeFormula t b
  | .neg a => ¬ NativeFormula t a
  | .existsReg i body => ∃ f, GeneratedNumeral compact f ∧ NativeFormula (writeNative t i f) body

theorem nativeFormula_exists {compact : Bool} (t : (executionDatum compact).State)
    (i : ℕ) (body : NFormula) :
    NativeFormula t (.existsReg i body) ↔
      ∃ n, NativeFormula (writeNative t i (naturalSection compact n)) body := by
  constructor
  · rintro ⟨f, hf, hb⟩
    obtain ⟨n, rfl⟩ := (generatedNumeral_iff f).1 hf
    exact ⟨n, hb⟩
  · rintro ⟨n, hb⟩
    exact ⟨_, generatedNumeral_naturalSection compact n, hb⟩

/-- Derived interpretation correspondence for arbitrary original full states.
There is no natural-valuedness assumption on their original content. -/
-- Review role: MAIN | Logicality.NativeArithmetic.nativeFormula_prepare
theorem nativeFormula_prepare {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    NativeFormula (prepareRegisters s ρ) φ ↔ numberFormula ρ φ := by
  induction φ generalizing ρ with
  | equal a b =>
    simp only [NativeFormula, ArithmeticHolds, denoteA_prepare, numberFormula]
    exact (naturalSection_injective compact).eq_iff
  | conj a b ha hb => simp only [NativeFormula, numberFormula, ha, hb]
  | disj a b ha hb => simp only [NativeFormula, numberFormula, ha, hb]
  | neg a ha => simp only [NativeFormula, numberFormula, ha]
  | existsReg i body ih =>
    simp only [nativeFormula_exists, writeNative_prepare, ih, numberFormula]

theorem nativeFormula_successor {compact : Bool} (t : (executionDatum compact).State)
    (ht : (executionDatum compact).Admissible t) (φ : NFormula) :
    NativeFormula ((executionDatum compact).successor t) φ ↔ NativeFormula t φ := by
  induction φ generalizing t with
  | equal a b =>
    have hv : (datum compact).Admissible (registerView t) := by
      rw [Datum.admissible_iff] at ht ⊢
      exact ht
    exact arithmeticHolds_successor_iff (registerView t) hv (a, b)
  | conj a b ha hb => simp only [NativeFormula, ha t ht, hb t ht]
  | disj a b ha hb => simp only [NativeFormula, ha t ht, hb t ht]
  | neg a ha => simp only [NativeFormula, ha t ht]
  | existsReg i body ih =>
    simp only [nativeFormula_exists]
    apply exists_congr
    intro n
    have hw := (writeNative_admissible_iff t i (naturalSection compact n)).2 ht
    have hc : (executionDatum compact).successor (writeNative t i (naturalSection compact n)) =
        writeNative ((executionDatum compact).successor t) i (naturalSection compact n) := by
      rw [successor_writeNative]
      exact congrArg (writeNative ((executionDatum compact).successor t) i)
        (sectionMap_scalarSection compact (stateGenerator t) n)
    rw [← hc]
    exact ih _ hw

theorem nativeFormula_event {compact : Bool} (s t : (executionDatum compact).State)
    (h : (executionDatum compact).Event s t) (φ : NFormula) :
    NativeFormula t φ ↔ NativeFormula s φ := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht := (executionDatum compact).event_output_unique h
    ((executionDatum compact).successor_event hs)
  rw [ht]
  exact nativeFormula_successor s hs φ

/-- The interpreted arithmetic graph has full reproductive witnesses, with the
source state still recoverable at both endpoints. -/
theorem preparedFormula_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (φ : NFormula)
    (hφ : numberFormula ρ φ) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) φ ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) φ := by
  have hp := (prepareRegisters_admissible_iff s ρ).2 hs
  refine ⟨?_, (nativeFormula_prepare s ρ φ).2 hφ,
    (nativeFormula_prepare ((datum compact).successor s) ρ φ).2 hφ⟩
  rw [← successor_prepareRegisters]
  exact (executionDatum compact).successor_event hp

end
end Drk.Logicality.NativeArithmetic
