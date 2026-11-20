import Drk.Papers.Logicality

/-! Native register calculation and quantified code graphs, with no oracle
predicate, new semantic premise, or change to full reproductive admission. -/

#print axioms Drk.Logicality.NativeArithmetic.closedSyntax_iff
#print axioms Drk.Logicality.NativeArithmetic.evalNumber_closedValue
#print axioms Drk.Logicality.NativeArithmetic.sourceView_prepare
#print axioms Drk.Logicality.NativeArithmetic.sourceView_write
#print axioms Drk.Logicality.NativeArithmetic.registerView_write
#print axioms Drk.Logicality.NativeArithmetic.prepareRegisters_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.writeNative_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.sourceView_runNative
#print axioms Drk.Logicality.NativeArithmetic.runNative_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.denoteA_prepare
#print axioms Drk.Logicality.NativeArithmetic.writeNative_prepare
#print axioms Drk.Logicality.NativeArithmetic.writeArithmetic_prepare
#print axioms Drk.Logicality.NativeArithmetic.runNative_prepare
#print axioms Drk.Logicality.NativeArithmetic.successor_prepareRegisters
#print axioms Drk.Logicality.NativeArithmetic.successor_writeNative
#print axioms Drk.Logicality.NativeArithmetic.successor_writeArithmetic
#print axioms Drk.Logicality.NativeArithmetic.successor_runNative
#print axioms Drk.Logicality.NativeArithmetic.runNative_event
#print axioms Drk.Logicality.NativeArithmetic.checkClosed_iff_nativeExecution
#print axioms Drk.Logicality.NativeArithmetic.generatedNumeral_naturalSection
#print axioms Drk.Logicality.NativeArithmetic.generatedNumeral_iff
#print axioms Drk.Logicality.NativeArithmetic.generatedNumeral_unique
#print axioms Drk.Logicality.NativeArithmetic.nativeFormula_exists
#print axioms Drk.Logicality.NativeArithmetic.nativeFormula_prepare
#print axioms Drk.Logicality.NativeArithmetic.nativeFormula_successor
#print axioms Drk.Logicality.NativeArithmetic.nativeFormula_event
#print axioms Drk.Logicality.NativeArithmetic.preparedFormula_reproduction
#print axioms Drk.Logicality.NativeArithmetic.evalNumber_update_fresh
#print axioms Drk.Logicality.NativeArithmetic.number_lessFormula
#print axioms Drk.Logicality.NativeArithmetic.number_pairFormula
#print axioms Drk.Logicality.NativeArithmetic.number_quotientRemainderFormula
#print axioms Drk.Logicality.NativeArithmetic.number_numericalProofFormula
#print axioms Drk.Logicality.NativeArithmetic.number_leafSubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.native_pairFormula
#print axioms Drk.Logicality.NativeArithmetic.native_quotientRemainderFormula
#print axioms Drk.Logicality.NativeArithmetic.native_numericalProofFormula
#print axioms Drk.Logicality.NativeArithmetic.native_leafSubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.native_numericalProof_preserves_check
#print axioms Drk.Logicality.NativeArithmetic.encodeATerm_surjective
#print axioms Drk.Logicality.NativeArithmetic.decodeATerm_total
#print axioms Drk.Logicality.NativeArithmetic.encode_decodeATerm
#print axioms Drk.Logicality.NativeArithmetic.encodeEquation_surjective
#print axioms Drk.Logicality.NativeArithmetic.encode_decodeEquation
#print axioms Drk.Logicality.NativeArithmetic.number_reflexivityFormula
#print axioms Drk.Logicality.NativeArithmetic.reflexivityFormula_iff_check
#print axioms Drk.Logicality.NativeArithmetic.native_reflexivity_iff_check
#print axioms Drk.Logicality.NativeArithmetic.native_reflexivity_witness

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

private def dependentProgram : List Instruction :=
  [(0, .lit 2), (1, .lit 3), (0, .plus (.ref 0) (.times (.ref 1) (.lit 4)))]

-- Actual executable numerical run: later instructions read earlier results.
#guard runNumbers dependentProgram (fun _ => 99) 0 == 14
#guard runNumbers dependentProgram (fun _ => 99) 1 == 3
#guard runNumbers dependentProgram (fun _ => 99) 2 == 99
#guard closedSyntax (.plus (.lit 2) (.times (.lit 3) (.lit 4)))
#guard !closedSyntax (.plus (.ref 0) (.lit 0))
#guard List.all (List.range 32) (fun n => (decodeATerm n).isSome)

-- The same run is identified with an actual native-register computation.
example {compact : Bool} (s : (datum compact).State) :
    (runNative dependentProgram (prepareRegisters s (fun _ => 99))).content (.inr 0) =
      naturalSection compact 14 := by
  rw [runNative_prepare]
  rfl

example {compact : Bool} (s : (datum compact).State) (program : List Instruction) :
    sourceView (runNative program (prepareRegisters s (fun _ => 0))) = s :=
  (sourceView_runNative _ program).trans (sourceView_prepare s _)

example {compact : Bool} (s : (datum compact).State) :
    NativeClosedAccept s (.plus (.lit 2) (.times (.lit 3) (.lit 4)), .lit 14) := by
  apply (checkClosed_iff_nativeExecution s _).1
  decide

example {compact : Bool} (s : (datum compact).State) :
    ¬ NativeClosedAccept s (.plus (.lit 2) (.lit 2), .lit 5) := by
  rw [← checkClosed_iff_nativeExecution]
  decide

-- A reference is rejected by the closed checker even if its current value is zero.
example {compact : Bool} (s : (datum compact).State) :
    ¬ NativeClosedAccept s (.ref 0, .lit 0) := by
  rw [← checkClosed_iff_nativeExecution]
  decide

-- Both pairing branches, equality boundary, and invalid division are checked.
example (ρ : ℕ → ℕ) : numberFormula ρ (pairFormula (.lit 2) (.lit 3) (.lit 11)) := by
  rw [number_pairFormula]
  norm_num [evalNumber, Nat.pair]
example (ρ : ℕ → ℕ) : numberFormula ρ (pairFormula (.lit 3) (.lit 2) (.lit 14)) := by
  rw [number_pairFormula]
  norm_num [evalNumber, Nat.pair]
example (ρ : ℕ → ℕ) : numberFormula ρ (pairFormula (.lit 3) (.lit 3) (.lit 15)) := by
  rw [number_pairFormula]
  norm_num [evalNumber, Nat.pair]
example (ρ : ℕ → ℕ) :
    ¬ numberFormula ρ (quotientRemainderFormula (.lit 9) (.lit 0) (.lit 0) (.lit 9)) := by
  rw [number_quotientRemainderFormula]
  norm_num [evalNumber]
example (ρ : ℕ → ℕ) :
    numberFormula ρ (quotientRemainderFormula (.lit 19) (.lit 8) (.lit 2) (.lit 3)) := by
  rw [number_quotientRemainderFormula]
  norm_num [evalNumber]

private def reflInput (wrong : Bool) : ℕ → ℕ
  | 0 => encodeAProof (.refl (.lit 1))
  | 1 => encodeEquation (.lit 1, .lit (if wrong then 2 else 1))
  | _ => 0

example : numberFormula (reflInput false) reflexivityFormula := by
  rw [number_reflexivityFormula]
  exact ⟨.lit 1, rfl, rfl⟩

example : ¬ numberFormula (reflInput true) reflexivityFormula := by
  rw [reflexivityFormula_iff_check]
  change ¬ (checkArithmeticProof (encodeAProof (.refl (.lit 1)))
    (encodeEquation (.lit 1, .lit 2)) = true ∧ _)
  rw [checkArithmeticProof_encode]
  decide

-- Full Output is still the complete original Specification for register states.
example {compact : Bool} (s t : (executionDatum compact).State) :
    (executionDatum compact).Event s t ↔
      Drk.FPL.ReproductiveSpecificationSymmetry.Specification s
        ((executionDatum compact).basis, t) := Iff.rfl
