import Drk.Papers.Logicality.TraceSequence
import Drk.Papers.Logicality.ClosedEvaluationTrace
import Drk.Papers.Logicality.SubstitutionTrace
import Drk.Papers.Logicality.EquationSubstitutionTrace
import Drk.Papers.Logicality.ProofCheckTrace
import Drk.Papers.Logicality.UniformProofTrace

/-! Full-datum recursive trace audit. Arithmetic formulas remain finite syntax;
no new checker atom, native_decide axiom or unbeta computation is used here. -/

#print axioms Drk.Logicality.NativeArithmetic.number_betaFormula
#print axioms Drk.Logicality.NativeArithmetic.traceSequenceCode_lookup
#print axioms Drk.Logicality.NativeArithmetic.traceSequence_exists
#print axioms Drk.Logicality.NativeArithmetic.number_betaFormula_traceSequence
#print axioms Drk.Logicality.NativeArithmetic.native_betaFormula
#print axioms Drk.Logicality.NativeArithmetic.traceSequence_reproduction
#print axioms Drk.Logicality.NativeArithmetic.number_closedCombineFormula
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationCode_encode
#print axioms Drk.Logicality.NativeArithmetic.closedResultCode_plus
#print axioms Drk.Logicality.NativeArithmetic.closedResultCode_times
#print axioms Drk.Logicality.NativeArithmetic.number_closedEvaluationRowFormula
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationRow_lit
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationRow_ref
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationRow_plus
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationRow_times
#print axioms Drk.Logicality.NativeArithmetic.number_closedEvaluationFormula_table
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationTable_correct
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationTable_correct_raw
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationTable_exists
#print axioms Drk.Logicality.NativeArithmetic.number_closedEvaluationFormula
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationFormula_some
#print axioms Drk.Logicality.NativeArithmetic.native_closedEvaluationFormula
#print axioms Drk.Logicality.NativeArithmetic.closedEvaluationFormula_reproduction
#print axioms Drk.Logicality.NativeArithmetic.termSubstitutionValue_encode
#print axioms Drk.Logicality.NativeArithmetic.substitutionStep_encode
#print axioms Drk.Logicality.NativeArithmetic.termSubstitutionValue_step
#print axioms Drk.Logicality.NativeArithmetic.substitutionSteps_sound
#print axioms Drk.Logicality.NativeArithmetic.substitutionStep_agrees
#print axioms Drk.Logicality.NativeArithmetic.substitutionTrace_exists
#print axioms Drk.Logicality.NativeArithmetic.substitutionTrace_iff_value
#print axioms Drk.Logicality.NativeArithmetic.number_binarySubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.number_substitutionRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_substitutionTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.native_substitutionTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.native_substitutionTrace_reproduction
#print axioms Drk.Logicality.NativeArithmetic.equationSubstitutionValue_encode
#print axioms Drk.Logicality.NativeArithmetic.number_equationLeftSubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.number_equationRightSubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.number_equationSubstitutionTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.equationSubstitutionTraceFormula_iff_decoded
#print axioms Drk.Logicality.NativeArithmetic.numericalSubstitutionCode_iff_traceValue
#print axioms Drk.Logicality.NativeArithmetic.number_numericalEquationSubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.native_equationSubstitutionTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.native_numericalEquationSubstitutionFormula
#print axioms Drk.Logicality.NativeArithmetic.native_equationSubstitutionTrace_reproduction
#print axioms Drk.Logicality.NativeArithmetic.native_numericalEquationSubstitution_reproduction
#print axioms Drk.Logicality.NativeArithmetic.closedValueTrace_sound
#print axioms Drk.Logicality.NativeArithmetic.closedValueTrace_complete
#print axioms Drk.Logicality.NativeArithmetic.closedValueTrace_iff
#print axioms Drk.Logicality.NativeArithmetic.checkClosed_iff_trace
#print axioms Drk.Logicality.NativeArithmetic.proofInferenceTrace_sound
#print axioms Drk.Logicality.NativeArithmetic.proofInferenceTrace_complete
#print axioms Drk.Logicality.NativeArithmetic.proofInferenceTrace_iff
#print axioms Drk.Logicality.NativeArithmetic.checkArithmeticProof_iff_trace
#print axioms Drk.Logicality.NativeArithmetic.proofInferenceTrace_unique
#print axioms Drk.Logicality.NativeArithmetic.proofInferenceTrace_native
#print axioms Drk.Logicality.NativeArithmetic.proofInferenceTrace_reproduction
#print axioms Drk.Logicality.NativeArithmetic.number_binaryProofRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_symmetryRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_transitivityRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_congruenceRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_addCommRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_literalEvaluationRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_binaryEvaluationRowFormula
#print axioms Drk.Logicality.NativeArithmetic.encodeAProof_surjective
#print axioms Drk.Logicality.NativeArithmetic.encode_decodeAProof
#print axioms Drk.Logicality.NativeArithmetic.symmetryRow_checked
#print axioms Drk.Logicality.NativeArithmetic.transitivityRow_checked
#print axioms Drk.Logicality.NativeArithmetic.congruenceRow_checked
#print axioms Drk.Logicality.NativeArithmetic.addCommRow_checked
#print axioms Drk.Logicality.NativeArithmetic.number_closedProofRowFormula
#print axioms Drk.Logicality.NativeArithmetic.number_instantiationRowFormula
#print axioms Drk.Logicality.NativeArithmetic.literalEvaluationRow_trace
#print axioms Drk.Logicality.NativeArithmetic.binaryEvaluationRow_trace
#print axioms Drk.Logicality.NativeArithmetic.closedProofRow_checked
#print axioms Drk.Logicality.NativeArithmetic.instantiationRow_checked
#print axioms Drk.Logicality.NativeArithmetic.checkArithmeticProof_iff_encodedTrace
#print axioms Drk.Logicality.NativeArithmetic.native_transitivityRow_reproduction

#print axioms Drk.Logicality.NativeArithmetic.number_existsBelow
#print axioms Drk.Logicality.NativeArithmetic.number_proofClosedCall
#print axioms Drk.Logicality.NativeArithmetic.number_proofSubstitutionCall
#print axioms Drk.Logicality.NativeArithmetic.number_leftProofChildFormula
#print axioms Drk.Logicality.NativeArithmetic.number_rightProofChildFormula
#print axioms Drk.Logicality.NativeArithmetic.binaryProofRow_children_lt
#print axioms Drk.Logicality.NativeArithmetic.proofRuleFormula_checked
#print axioms Drk.Logicality.NativeArithmetic.number_uniformProofTraceFormula_table
#print axioms Drk.Logicality.NativeArithmetic.uniformProofTable_checked
#print axioms Drk.Logicality.NativeArithmetic.uniformProofTraceFormula_sound
#print axioms Drk.Logicality.NativeArithmetic.proofCheckingCode_encode
#print axioms Drk.Logicality.NativeArithmetic.proofCheckingCode_eq_succ_iff
#print axioms Drk.Logicality.NativeArithmetic.proofRowEnvironment_agrees
#print axioms Drk.Logicality.NativeArithmetic.proofRuleFormula_complete
#print axioms Drk.Logicality.NativeArithmetic.uniformProofTable_exists
#print axioms Drk.Logicality.NativeArithmetic.number_uniformProofTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.native_uniformProofTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.uniformProofTraceFormula_reproduction
#print axioms Drk.Logicality.NativeArithmetic.uniformProofTrace_checkedWitness

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

-- Failure and successful zero have distinct result codes.
example : closedResultCode none = 0 ∧ closedResultCode (some 0) = 1 := by decide

private def evaluationInput (a : ATerm) (result : ℕ) : ℕ → ℕ
  | 0 => encodeATerm a
  | 1 => result
  | _ => 0

example : numberFormula (evaluationInput (.lit 0) 1) closedEvaluationFormula := by
  rw [number_closedEvaluationFormula]
  change 1 = closedEvaluationCode (encodeATerm (.lit 0))
  rw [closedEvaluationCode_encode]
  rfl

example : ¬ numberFormula (evaluationInput (.lit 0) 0) closedEvaluationFormula := by
  rw [number_closedEvaluationFormula]
  change ¬ (0 = closedEvaluationCode (encodeATerm (.lit 0)))
  rw [closedEvaluationCode_encode]
  decide

-- Even multiplication by zero does not turn an open reference into a closed run.
example : numberFormula (evaluationInput (.times (.lit 0) (.ref 9)) 0)
    closedEvaluationFormula := by
  rw [number_closedEvaluationFormula]
  change 0 = closedEvaluationCode (encodeATerm (.times (.lit 0) (.ref 9)))
  rw [closedEvaluationCode_encode]
  rfl

example : ¬ numberFormula (evaluationInput (.times (.lit 0) (.ref 9)) 1)
    closedEvaluationFormula := by
  rw [number_closedEvaluationFormula]
  change ¬ (1 = closedEvaluationCode (encodeATerm (.times (.lit 0) (.ref 9))))
  rw [closedEvaluationCode_encode]
  decide

-- A real recursive replacement whose output exceeds the input-code bound.
private def recursiveReplacement : ATerm := .plus (.lit 0) (.lit 1)
private def recursiveSubstitutionInput : ATerm := .plus (.ref 0) (.lit 0)
private def recursiveSubstitutionOutput : ATerm := .plus recursiveReplacement (.lit 0)

private def substitutionInput : ℕ → ℕ
  | 0 => 0
  | 1 => encodeATerm recursiveReplacement
  | 2 => encodeATerm recursiveSubstitutionInput
  | 3 => encodeATerm recursiveSubstitutionOutput
  | _ => 0

example : encodeATerm recursiveSubstitutionInput < encodeATerm recursiveSubstitutionOutput := by
  decide

example : numberFormula substitutionInput substitutionTraceFormula := by
  rw [number_substitutionTraceFormula]
  change encodeATerm recursiveSubstitutionOutput =
    termSubstitutionValue 0 (encodeATerm recursiveReplacement)
      (encodeATerm recursiveSubstitutionInput)
  rw [termSubstitutionValue_encode]
  rfl

example : ¬ numberFormula
    (Function.update substitutionInput 3 (encodeATerm recursiveSubstitutionInput))
    substitutionTraceFormula := by
  rw [number_substitutionTraceFormula]
  change ¬ (encodeATerm recursiveSubstitutionInput =
    termSubstitutionValue 0 (encodeATerm recursiveReplacement)
      (encodeATerm recursiveSubstitutionInput))
  rw [termSubstitutionValue_encode, encodeATerm_injective.eq_iff]
  decide

-- Both equation components change; a different reference remains untouched.
private def equationInput : Equation :=
  (.plus (.ref 0) (.lit 1), .times (.ref 0) (.ref 1))
private def equationOutput : Equation :=
  (.plus (.lit 2) (.lit 1), .times (.lit 2) (.ref 1))
private def equationWrongOutput : Equation :=
  (.plus (.lit 2) (.lit 1), .times (.ref 0) (.ref 1))

private def numericalInput : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => encodeEquation equationInput
  | 3 => encodeEquation equationOutput
  | _ => 0

example : numberFormula numericalInput numericalEquationSubstitutionFormula := by
  rw [number_numericalEquationSubstitutionFormula]
  change numericalSubstitutionCode 0 (encodeEquation equationInput) 2 =
    some (encodeEquation equationOutput)
  rw [numericalSubstitutionCode_encode]
  rfl

example : ¬ numberFormula
    (Function.update numericalInput 3 (encodeEquation equationWrongOutput))
    numericalEquationSubstitutionFormula := by
  rw [number_numericalEquationSubstitutionFormula]
  change ¬ (numericalSubstitutionCode 0 (encodeEquation equationInput) 2 =
    some (encodeEquation equationWrongOutput))
  rw [numericalSubstitutionCode_encode, Option.some.injEq, encodeEquation_injective.eq_iff]
  decide

-- Successful transitivity requires exactly matching middle syntax.
private def linkedProof : AProof :=
  .trans (.closed (.plus (.lit 1) (.lit 1), .lit 2)) (.refl (.lit 2))
private def mismatchedProof : AProof :=
  .trans (.refl (.plus (.lit 1) (.lit 1))) (.refl (.lit 2))
private def linkedConclusion : Equation := (.plus (.lit 1) (.lit 1), .lit 2)

example : checkArithmeticProof (encodeAProof linkedProof) (encodeEquation linkedConclusion) = true := by
  rw [checkArithmeticProof_encode]
  decide

example : ProofInferenceTrace linkedProof linkedConclusion := by
  rw [proofInferenceTrace_iff]
  decide

-- The two middle terms denote the same numeral but are different syntax.
example : checkArithmeticProof (encodeAProof mismatchedProof) (encodeEquation linkedConclusion) ≠ true := by
  change ¬ (checkArithmeticProof (encodeAProof mismatchedProof) (encodeEquation linkedConclusion) = true)
  rw [checkArithmeticProof_encode]
  decide

example : ¬ ProofInferenceTrace mismatchedProof linkedConclusion := by
  rw [proofInferenceTrace_iff]
  decide

-- Sequence lookup is proved without evaluating the large Chinese-remainder code.
example (ρ : ℕ → ℕ) : numberFormula ρ
    (betaFormula (.lit (traceSequenceCode [0, 7, 0])) (.lit 1) (.lit 7)) := by
  exact (number_betaFormula_traceSequence ρ [0, 7, 0] ⟨1, by decide⟩ (.lit 7)).2 rfl

-- Every source section remains recoverable in the actual native representation.
example {compact : Bool} (s : (datum compact).State) :
    sourceView (prepareRegisters s numericalInput) = s := rfl

example {compact : Bool} (s t : (executionDatum compact).State) :
    (executionDatum compact).Event s t ↔
      Drk.FPL.ReproductiveSpecificationSymmetry.Specification s
        ((executionDatum compact).basis, t) := Iff.rfl

-- The concrete recursive graph has a FULL specified reproductive event.
example {compact : Bool} (s : (datum compact).State) (hs : (datum compact).Admissible s) :
    Drk.FPL.ReproductiveSpecificationSymmetry.Specification (prepareRegisters s numericalInput)
      ((executionDatum compact).basis,
        prepareRegisters ((datum compact).successor s) numericalInput) ∧
    NativeFormula (prepareRegisters s numericalInput) numericalEquationSubstitutionFormula := by
  have hcode : numericalSubstitutionCode (numericalInput 0) (numericalInput 2)
      (numericalInput 1) = some (numericalInput 3) := by
    change numericalSubstitutionCode 0 (encodeEquation equationInput) 2 =
      some (encodeEquation equationOutput)
    rw [numericalSubstitutionCode_encode]
    rfl
  have h := native_numericalEquationSubstitution_reproduction s hs numericalInput hcode
  exact ⟨h.1, h.2.1⟩

-- Each rule is tested through the COMPLETE recursive formula, without evaluating
-- the potentially large beta witness. The correspondence theorem handles it.
private def checkerInputs (p : AProof) (e : Equation) : ℕ → ℕ
  | 0 => encodeAProof p
  | 1 => encodeEquation e
  | _ => 0

example : numberFormula (checkerInputs (.refl (.ref 3)) (.ref 3, .ref 3)) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.refl (.ref 3))) (encodeEquation (.ref 3, .ref 3)) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (.closed (.times (.lit 2) (.lit 3), .lit 6)) (.times (.lit 2) (.lit 3), .lit 6)) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.closed (.times (.lit 2) (.lit 3), .lit 6))) (encodeEquation (.times (.lit 2) (.lit 3), .lit 6)) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (.symm (.closed (.plus (.lit 1) (.lit 1), .lit 2))) (.lit 2, .plus (.lit 1) (.lit 1))) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.symm (.closed (.plus (.lit 1) (.lit 1), .lit 2)))) (encodeEquation (.lit 2, .plus (.lit 1) (.lit 1))) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (linkedProof) linkedConclusion) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (linkedProof)) (encodeEquation linkedConclusion) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (.plus (.refl (.ref 0)) (.closed (.plus (.lit 0) (.lit 1), .lit 1))) (.plus (.ref 0) (.plus (.lit 0) (.lit 1)), .plus (.ref 0) (.lit 1))) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.plus (.refl (.ref 0)) (.closed (.plus (.lit 0) (.lit 1), .lit 1)))) (encodeEquation (.plus (.ref 0) (.plus (.lit 0) (.lit 1)), .plus (.ref 0) (.lit 1))) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (.times (.refl (.ref 0)) (.closed (.plus (.lit 0) (.lit 1), .lit 1))) (.times (.ref 0) (.plus (.lit 0) (.lit 1)), .times (.ref 0) (.lit 1))) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.times (.refl (.ref 0)) (.closed (.plus (.lit 0) (.lit 1), .lit 1)))) (encodeEquation (.times (.ref 0) (.plus (.lit 0) (.lit 1)), .times (.ref 0) (.lit 1))) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (.inst 0 (.plus (.ref 1) (.lit 2)) (.addComm (.ref 0) (.lit 1))) (.plus (.plus (.ref 1) (.lit 2)) (.lit 1), .plus (.lit 1) (.plus (.ref 1) (.lit 2)))) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.inst 0 (.plus (.ref 1) (.lit 2)) (.addComm (.ref 0) (.lit 1)))) (encodeEquation (.plus (.plus (.ref 1) (.lit 2)) (.lit 1), .plus (.lit 1) (.plus (.ref 1) (.lit 2)))) = true
  rw [checkArithmeticProof_encode]
  decide

example : numberFormula (checkerInputs (.addComm (.times (.ref 0) (.lit 2)) (.ref 1)) (.plus (.times (.ref 0) (.lit 2)) (.ref 1), .plus (.ref 1) (.times (.ref 0) (.lit 2)))) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change checkArithmeticProof (encodeAProof (.addComm (.times (.ref 0) (.lit 2)) (.ref 1))) (encodeEquation (.plus (.times (.ref 0) (.lit 2)) (.ref 1), .plus (.ref 1) (.times (.ref 0) (.lit 2)))) = true
  rw [checkArithmeticProof_encode]
  decide

example : ¬ numberFormula (checkerInputs (mismatchedProof) linkedConclusion) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change ¬ (checkArithmeticProof (encodeAProof (mismatchedProof)) (encodeEquation linkedConclusion) = true)
  rw [checkArithmeticProof_encode]
  decide

example : ¬ numberFormula (checkerInputs (.closed (.ref 0, .ref 0)) (.ref 0, .ref 0)) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change ¬ (checkArithmeticProof (encodeAProof (.closed (.ref 0, .ref 0))) (encodeEquation (.ref 0, .ref 0)) = true)
  rw [checkArithmeticProof_encode]
  decide

example : ¬ numberFormula (checkerInputs (.inst 0 (.lit 0) (.closed (.ref 0, .ref 0))) (.lit 0, .lit 0)) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change ¬ (checkArithmeticProof (encodeAProof (.inst 0 (.lit 0) (.closed (.ref 0, .ref 0)))) (encodeEquation (.lit 0, .lit 0)) = true)
  rw [checkArithmeticProof_encode]
  decide

example : ¬ numberFormula (checkerInputs (.refl (.lit 0)) (.lit 0, .lit 1)) uniformProofTraceFormula := by
  rw [number_uniformProofTraceFormula]
  change ¬ (checkArithmeticProof (encodeAProof (.refl (.lit 0))) (encodeEquation (.lit 0, .lit 1)) = true)
  rw [checkArithmeticProof_encode]
  decide
