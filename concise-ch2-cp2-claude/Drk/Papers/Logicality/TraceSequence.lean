import Drk.Papers.Logicality.ArithmeticRelations
import Mathlib.Logic.Godel.GodelBetaFunction

/-! A finite arithmetic formula for Gödel beta lookup. The concrete sequence
encoder and its existence proof come from the pinned mathlib Chinese remainder
construction. The formula contains only the existing arithmetic syntax. No list
lookup, decoder, or arbitrary predicate is introduced as an arithmetic atom. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Arithmetic expansion of the beta lookup graph, with three fresh quantified
registers for the paired parameters and division quotient. -/
def betaFormula (code index value : ATerm) : NFormula :=
  let k := max (max (referenceBound code) (referenceBound index)) (referenceBound value)
  .existsReg k (.existsReg (k + 1) (.existsReg (k + 2)
    (.conj (pairFormula (.ref k) (.ref (k + 1)) code)
      (quotientRemainderFormula (.ref k)
        (.plus (.times (.plus index (.lit 1)) (.ref (k + 1))) (.lit 1))
        (.ref (k + 2)) value))))

/-- Exact graph interpretation of beta lookup, for arbitrary input terms and
arbitrary environments. Fresh-register construction prevents variable capture. -/
theorem number_betaFormula (ρ : ℕ → ℕ) (code index value : ATerm) :
    numberFormula ρ (betaFormula code index value) ↔
      evalNumber ρ value = Nat.beta (evalNumber ρ code) (evalNumber ρ index) := by
  let k := max (max (referenceBound code) (referenceBound index)) (referenceBound value)
  have hc : referenceBound code ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hi : referenceBound index ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hv : referenceBound value ≤ k := le_max_right _ _
  have fresh (a : ATerm) (ha : referenceBound a ≤ k) (x y q : ℕ) :
      evalNumber (Function.update (Function.update (Function.update ρ k x) (k + 1) y)
        (k + 2) q) a = evalNumber ρ a := by
    rw [evalNumber_update_fresh _ a (k + 2) q (by omega),
      evalNumber_update_fresh _ a (k + 1) y (by omega),
      evalNumber_update_fresh ρ a k x ha]
  change (∃ x y q, numberFormula
    (Function.update (Function.update (Function.update ρ k x) (k + 1) y) (k + 2) q)
    (.conj (pairFormula (.ref k) (.ref (k + 1)) code)
      (quotientRemainderFormula (.ref k)
        (.plus (.times (.plus index (.lit 1)) (.ref (k + 1))) (.lit 1))
        (.ref (k + 2)) value))) ↔ _
  simp only [numberFormula, number_pairFormula, number_quotientRemainderFormula]
  simp only [fresh code hc, fresh value hv, evalNumber, fresh index hi]
  simp only [Function.update_apply, show k ≠ k + 2 by omega,
    show k ≠ k + 1 by omega, show k + 1 ≠ k + 2 by omega,
    if_false, if_true]
  constructor
  · rintro ⟨x, y, q, hcode, _, _, hvalue⟩
    simpa [Nat.beta, hcode] using hvalue
  · intro h
    refine ⟨(evalNumber ρ code).unpair.1, (evalNumber ρ code).unpair.2,
      (evalNumber ρ code).unpair.1 / ((evalNumber ρ index + 1) *
        (evalNumber ρ code).unpair.2 + 1), ?_⟩
    exact ⟨(Nat.pair_unpair _).symm, by omega, rfl, h⟩

/-- Concrete finite sequence encoding, without an assumed coding-completeness
field. The proof uses the current dependency's Chinese remainder construction. -/
def traceSequenceCode (values : List ℕ) : ℕ := Nat.unbeta values

/-- Each finite sequence entry is recovered exactly by the same lookup used in
the expanded arithmetic formula. -/
theorem traceSequenceCode_lookup (values : List ℕ) (i : Fin values.length) :
    Nat.beta (traceSequenceCode values) i = values[i] :=
  Nat.beta_unbeta_coe values i

/-- Every finite numeric trace has an actual beta code. The result supplies a
witness, rather than postulating a coding completeness assumption. -/
theorem traceSequence_exists (values : List ℕ) :
    ∃ code, ∀ i : Fin values.length, Nat.beta code i = values[i] :=
  ⟨traceSequenceCode values, traceSequenceCode_lookup values⟩

/-- The lookup formula recognizes precisely each encoded entry at every index
inside the finite trace. Values outside its supplied length are unconstrained. -/
theorem number_betaFormula_traceSequence (ρ : ℕ → ℕ) (values : List ℕ)
    (i : Fin values.length) (value : ATerm) :
    numberFormula ρ (betaFormula (.lit (traceSequenceCode values)) (.lit i) value) ↔
      evalNumber ρ value = values[i] := by
  rw [number_betaFormula]
  simp only [evalNumber, traceSequenceCode_lookup]

noncomputable section

/-- The arithmetic trace lookup is interpreted in the full prepared native
state, retaining all source content and the complete reproductive datum. -/
theorem native_betaFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (code index value : ATerm) :
    NativeFormula (prepareRegisters s ρ) (betaFormula code index value) ↔
      evalNumber ρ value = Nat.beta (evalNumber ρ code) (evalNumber ρ index) :=
  (nativeFormula_prepare s ρ _).trans (number_betaFormula ρ code index value)

/-- Every entry of a finite trace has a native formula and actual full
reproductive witnesses; the native successor is unchanged. -/
theorem traceSequence_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (values : List ℕ) (i : Fin values.length) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ)
      (betaFormula (.lit (traceSequenceCode values)) (.lit i) (.lit values[i])) ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ)
      (betaFormula (.lit (traceSequenceCode values)) (.lit i) (.lit values[i])) := by
  apply preparedFormula_reproduction s hs ρ
  exact (number_betaFormula_traceSequence ρ values i (.lit values[i])).2 rfl

end
end Drk.Logicality.NativeArithmetic
