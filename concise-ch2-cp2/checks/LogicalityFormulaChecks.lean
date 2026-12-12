import Drk.Papers.Logicality.FormulaCoding
import Drk.Papers.Logicality.FormulaDiagonal
import Drk.Papers.Logicality.FormulaWitness
import Drk.Papers.Logicality.FormulaScope

/-! Formula coding and scoped semantic diagonal checks. The private proposal
checker diagnostic concerns only that atomic wrapper, never the full datum. -/

#print axioms Drk.Logicality.NativeArithmetic.decode_encodeNFormula
#print axioms Drk.Logicality.NativeArithmetic.encodeNFormula_injective
#print axioms Drk.Logicality.NativeArithmetic.encodeNFormula_surjective
#print axioms Drk.Logicality.NativeArithmetic.decodeNFormula_total
#print axioms Drk.Logicality.NativeArithmetic.encode_decodeNFormula
#print axioms Drk.Logicality.NativeArithmetic.decodeNFormula_eq_some_iff
#print axioms Drk.Logicality.NativeArithmetic.number_bindNumeral
#print axioms Drk.Logicality.NativeArithmetic.number_substZeroFormula
#print axioms Drk.Logicality.NativeArithmetic.encode_substZeroFormula
#print axioms Drk.Logicality.NativeArithmetic.encode_selfSubstZeroFormula
#print axioms Drk.Logicality.NativeArithmetic.decode_diagCode
#print axioms Drk.Logicality.NativeArithmetic.diagCode_decodes
#print axioms Drk.Logicality.NativeArithmetic.number_diagFormula
#print axioms Drk.Logicality.NativeArithmetic.number_selfDiagFormula
#print axioms Drk.Logicality.NativeArithmetic.number_diagonalTemplate
#print axioms Drk.Logicality.NativeArithmetic.number_diagonalFixedPoint
#print axioms Drk.Logicality.NativeArithmetic.native_bindNumeral
#print axioms Drk.Logicality.NativeArithmetic.native_diagFormula
#print axioms Drk.Logicality.NativeArithmetic.native_selfDiagFormula
#print axioms Drk.Logicality.NativeArithmetic.native_diagonalFixedPoint
#print axioms Drk.Logicality.NativeArithmetic.diagonalFixedPoint_reproductive_iff
#print axioms Drk.Logicality.NativeArithmetic.diagonalFixedPoint_reproduction

#print axioms Drk.Logicality.NativeArithmetic.formulaPacketView_packet
#print axioms Drk.Logicality.NativeArithmetic.sourceView_formulaPacket
#print axioms Drk.Logicality.NativeArithmetic.sourceView_formulaPacketView
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_code
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_code_readOrigin
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_valuation
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_valuation_readOrigin
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_injective
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.formulaPacketView_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.successor_formulaPacket
#print axioms Drk.Logicality.NativeArithmetic.formulaPacketView_successor
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_event_iff
#print axioms Drk.Logicality.NativeArithmetic.orbit_formulaPacket
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_orbit_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_four_returns
#print axioms Drk.Logicality.NativeArithmetic.storedFormulaHolds_packet_iff
#print axioms Drk.Logicality.NativeArithmetic.formulaCode_successor_iff
#print axioms Drk.Logicality.NativeArithmetic.storedFormulaHolds_successor_iff
#print axioms Drk.Logicality.NativeArithmetic.storedFormulaHolds_event_iff
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_reproduction
#print axioms Drk.Logicality.NativeArithmetic.formulaPacket_history
#print axioms Drk.Logicality.NativeArithmetic.evalNumber_congr_registers
#print axioms Drk.Logicality.NativeArithmetic.numberFormula_congr_registers
#print axioms Drk.Logicality.NativeArithmetic.numberFormula_update_not_free
#print axioms Drk.Logicality.NativeArithmetic.numberFormula_closed
#print axioms Drk.Logicality.NativeArithmetic.nativeFormula_closed
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_bindNumeral
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_diagFormula
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_selfDiagFormula
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_diagonalFixedPoint
#print axioms Drk.Logicality.NativeArithmetic.number_diagonalFixedPoint_fresh
#print axioms Drk.Logicality.NativeArithmetic.diagonalFixedPoint_closed
#print axioms Drk.Logicality.NativeArithmetic.closed_diagonalFixedPoint
#print axioms Drk.Logicality.NativeArithmetic.native_closed_diagonalFixedPoint
#print axioms Drk.Logicality.NativeArithmetic.stored_diagonalFixedPoint_iff
#print axioms Drk.Logicality.NativeArithmetic.stored_diagonal_reproductive_iff
#print axioms Drk.Logicality.NativeArithmetic.stored_diagonal_history_iff

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

-- Decoding retains quantifier indices, negation and the whole bound body.
example : decodeNFormula (encodeNFormula
    (.existsReg 2 (.neg (.conj (.equal (.ref 2) (.lit 3)) (.equal (.ref 0) (.ref 2)))))) =
      some (.existsReg 2 (.neg (.conj (.equal (.ref 2) (.lit 3)) (.equal (.ref 0) (.ref 2))))) :=
  decode_encodeNFormula _

-- Outer binding affects free occurrences; the inner binder still shadows it.
example (ρ : ℕ → ℕ) : numberFormula ρ (bindNumeral 0 3
    (.conj (.equal (.ref 0) (.lit 3))
      (.existsReg 0 (.equal (.ref 0) (.lit 9))))) := by
  rw [number_bindNumeral]
  refine ⟨?_, 9, ?_⟩ <;> simp [numberFormula, evalNumber]

private def diagonalGraphInput (n c output : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => c
  | 2 => output
  | _ => 0

-- The graph is correct for arbitrary raw formula codes, without size bounds.
example (n c : ℕ) :
    numberFormula (diagonalGraphInput n c (diagCode n c)) diagFormula := by
  rw [number_diagFormula]
  rfl

example (n c : ℕ) :
    ¬ numberFormula (diagonalGraphInput n c (diagCode n c + 1)) diagFormula := by
  rw [number_diagFormula]
  change ¬ (diagCode n c + 1 = diagCode n c)
  omega

-- Register 20 is local only to the arithmetic graph; its sibling target is free
-- to read the original register 20. The resulting formula need not be closed.
private def readsRegister20 : NFormula := .equal (.ref 20) (.lit 7)

example (ρ : ℕ → ℕ) :
    numberFormula ρ (diagonalFixedPoint readsRegister20) ↔ ρ 20 = 7 := by
  rw [number_diagonalFixedPoint]
  simp [readsRegister20, numberFormula, evalNumber]

-- For an arbitrary target, discarding the register-0 assignment changes its
-- meaning. This checks the exact two-register theorem, not a theory obstruction.
private def readsRegisterZero : NFormula := .equal (.ref 0) (.lit 0)

example : numberFormula
    (Function.update (fun _ => 0) 1 (encodeNFormula (diagonalFixedPoint readsRegisterZero)))
    readsRegisterZero := by
  simp [readsRegisterZero, numberFormula, evalNumber]

example : ¬ numberFormula (fun _ => 0) (diagonalFixedPoint readsRegisterZero) := by
  rw [number_diagonalFixedPoint]
  simp only [readsRegisterZero, numberFormula, evalNumber,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
  have hpos (φ : NFormula) : 0 < encodeNFormula (.existsReg 1 φ) := by
    simp only [encodeNFormula]
    omega
  exact Nat.ne_of_gt (hpos (.conj selfDiagFormula (.equal (.ref 0) (.lit 0))))

-- EXACT checker from the pasted proposal, PRIVATE and used only diagnostically.
-- Its rejection of non-atomic syntax is a limitation of this wrapper. It is
-- neither installed as the quantified calculus nor evidence against Logicality.
private def proposalAtomicCheck (pCode φCode : ℕ) : Bool :=
  (φCode % 5 == 0) && checkArithmeticProof pCode (φCode / 5)

example (p : ℕ) (a b : NFormula) :
    proposalAtomicCheck p (encodeNFormula (.conj a b)) = false := by
  simp [proposalAtomicCheck, encodeNFormula, Nat.add_mod]

example (p : ℕ) (a b : NFormula) :
    proposalAtomicCheck p (encodeNFormula (.disj a b)) = false := by
  simp [proposalAtomicCheck, encodeNFormula, Nat.add_mod]

example (p : ℕ) (a : NFormula) :
    proposalAtomicCheck p (encodeNFormula (.neg a)) = false := by
  simp [proposalAtomicCheck, encodeNFormula, Nat.add_mod]

example (p i : ℕ) (a : NFormula) :
    proposalAtomicCheck p (encodeNFormula (.existsReg i a)) = false := by
  simp [proposalAtomicCheck, encodeNFormula, Nat.add_mod]

private def trueQuantifiedDiagnostic : NFormula :=
  .existsReg 0 (.equal (.ref 0) (.ref 0))

example (p : ℕ) : proposalAtomicCheck p (encodeNFormula trueQuantifiedDiagnostic) = false := by
  simp [proposalAtomicCheck, encodeNFormula, trueQuantifiedDiagnostic, Nat.add_mod]

-- The rejected diagnostic formula is still true in the actual native datum.
example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) trueQuantifiedDiagnostic := by
  apply (nativeFormula_prepare s ρ trueQuantifiedDiagnostic).2
  exact ⟨0, rfl⟩

-- Its whole prepared state also undergoes the original complete reproduction.
example {compact : Bool} (s : (datum compact).State) (hs : (datum compact).Admissible s)
    (ρ : ℕ → ℕ) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) trueQuantifiedDiagnostic ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) trueQuantifiedDiagnostic :=
  preparedFormula_reproduction s hs ρ trueQuantifiedDiagnostic ⟨0, rfl⟩

-- Free-register computation observes binding and leaves unrelated inputs free.
example : formulaRegisters (.existsReg 0
    (.conj (.equal (.ref 0) (.lit 1)) (.equal (.ref 1) (.ref 2)))) = {1, 2} := by decide

private def singleCodeTarget : NFormula := .equal (.ref 1) (.ref 1)

example : formulaRegisters (diagonalFixedPoint singleCodeTarget) = ∅ :=
  diagonalFixedPoint_closed singleCodeTarget (by decide)

example : formulaRegisters (diagonalFixedPoint readsRegister20) = {20} := by
  rw [formulaRegisters_diagonalFixedPoint]
  decide

-- This simple target gives a genuinely closed, native diagonal sentence.
-- No provability predicate or incompleteness claim is attached to this example.
example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) (diagonalFixedPoint singleCodeTarget) := by
  apply (nativeFormula_prepare s ρ _).2
  apply (closed_diagonalFixedPoint ρ singleCodeTarget (by decide)).2.mpr
  rfl

-- The actual syntax/valuation carrier retains all original source content.
example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) (φ : NFormula) :
    sourceView (formulaPacket s ρ φ) = s := rfl

-- Stored truth is evaluated from the stored formula, not an assigned status bit.
example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    ¬ StoredFormulaHolds (formulaPacket s ρ (.equal (.lit 0) (.lit 1))) := by
  rw [storedFormulaHolds_packet_iff]
  change ¬ ((0 : ℕ) = 1)
  decide

-- The genuine full event now includes the recoverable diagonal syntax code.
example {compact : Bool} (s : (datum compact).State) (hs : (datum compact).Admissible s)
    (ρ : ℕ → ℕ) :
    (executionDatum compact).Event (formulaPacket s ρ (diagonalFixedPoint singleCodeTarget))
      (formulaPacket ((datum compact).successor s) ρ (diagonalFixedPoint singleCodeTarget)) ∧
    StoredFormulaHolds (formulaPacket s ρ (diagonalFixedPoint singleCodeTarget)) ∧
    (formulaPacket s ρ (diagonalFixedPoint singleCodeTarget)).content (.inr 0) =
      naturalSection compact (encodeNFormula (diagonalFixedPoint singleCodeTarget)) := by
  have hnum : numberFormula ρ (diagonalFixedPoint singleCodeTarget) :=
    (closed_diagonalFixedPoint ρ singleCodeTarget (by decide)).2.mpr rfl
  obtain ⟨he, ht, _, hc, _⟩ := formulaPacket_reproduction s hs ρ _ hnum
  exact ⟨he, ht, hc⟩
