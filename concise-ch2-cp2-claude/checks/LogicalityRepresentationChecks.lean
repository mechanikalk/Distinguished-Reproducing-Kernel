import Drk.Papers.Logicality.BoundedProofChecking
import Drk.Papers.Logicality.TraceScope
import Drk.Papers.Logicality.TraceFormulaDerivations
import Drk.Papers.Logicality.TraceProofCoding
import Drk.Papers.Logicality.InternalRepresentation

#print axioms Drk.Logicality.NativeArithmetic.number_lessAt_closed
#print axioms Drk.Logicality.NativeArithmetic.number_boundedAt
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProof_iff
#print axioms Drk.Logicality.NativeArithmetic.inferTraceProof_base
#print axioms Drk.Logicality.NativeArithmetic.inferTraceProof_closedNotLess
#print axioms Drk.Logicality.NativeArithmetic.checkTraceChildren_iff
#print axioms Drk.Logicality.NativeArithmetic.inferTraceProof_bounded
#print axioms Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProof_sound_number
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProof_base
#print axioms Drk.Logicality.NativeArithmetic.checkNProof_traceEmbedding
#print axioms Drk.Logicality.NativeArithmetic.inferTraceProof_sound
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProof_sound

#print axioms Drk.Logicality.NativeArithmetic.closedValue_of_termRegisters_eq_empty
#print axioms Drk.Logicality.NativeArithmetic.termRegisters_substituteNumeral
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_substituteNFormula
#print axioms Drk.Logicality.NativeArithmetic.substituteA_numeral_of_not_mem

#print axioms Drk.Logicality.NativeArithmetic.traceFormulaNodes_substitute
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_recognizes
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_sound
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_iff
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_substitute
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_substitute_bool
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_derivation
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_complete

#print axioms Drk.Logicality.NativeArithmetic.decode_encodeTraceProof
#print axioms Drk.Logicality.NativeArithmetic.decode_encodeTraceChildren
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_injective
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceChildren_injective
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProofCode_encode
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProofCode_iff
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound
#print axioms Drk.Logicality.NativeArithmetic.checkNProof_traceCodeEmbedding

#print axioms Drk.Logicality.NativeArithmetic.number_checkerInstance
#print axioms Drk.Logicality.NativeArithmetic.checkerInstance_closed
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_uniformNProofTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_checkerInstance
#print axioms Drk.Logicality.NativeArithmetic.checkerInstance_trace_iff
#print axioms Drk.Logicality.NativeArithmetic.checkerInstance_codedTrace_iff
#print axioms Drk.Logicality.NativeArithmetic.native_checkerInstance
#print axioms Drk.Logicality.NativeArithmetic.stored_checkerInstance_iff
#print axioms Drk.Logicality.NativeArithmetic.checkerInstance_reproduction
#print axioms Drk.Logicality.NativeArithmetic.checkerInstance_history
#print axioms Drk.Logicality.NativeArithmetic.sourceView_traceCertificatePacket
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_formula
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_certificate
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_valuation
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_admissible_iff
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_checked
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_reproduction
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_history
#print axioms Drk.Logicality.NativeArithmetic.traceCertificatePacket_four_returns
#print axioms Drk.Logicality.NativeArithmetic.checkNProof_traceCertificateWitness

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

-- Numeral substitution retains binder 2. Rebuilding the macro chooses binder 0.
-- This concerns exact formula syntax, not failure of the reproductive datum.
private def retainedComparison : NFormula :=
  substituteNFormula 1 2 (substituteNFormula 0 3 (lessFormula (.ref 0) (.ref 1)))

example : retainedComparison = lessAt 2 (.lit 3) (.lit 2) := rfl

example : lessFormula (.lit 3) (.lit 2) = lessAt 0 (.lit 3) (.lit 2) := rfl

example : retainedComparison ≠ lessFormula (.lit 3) (.lit 2) := by decide

example : checkTraceProof (.closedNotLess 2 (.lit 3) (.lit 2))
    (.neg retainedComparison) = true := by
  rw [checkTraceProof_iff]
  exact inferTraceProof_closedNotLess 2 (.lit 3) (.lit 2) 3 2 rfl rfl (by decide)

-- Existing quantified proofs embed without changing their original inference.
example : inferTraceProof (.base (.eq (.refl (.lit 0)))) =
    some (.equal (.lit 0) (.lit 0)) := by rw [inferTraceProof]; rfl

example : inferTraceProof (.base (.eq (.closed (.lit 0, .lit 1)))) = none := by rw [inferTraceProof]; rfl

-- Closed comparison evaluates arithmetic; open terms and false claims fail.
example : inferTraceProof (.closedNotLess 8 (.plus (.lit 1) (.lit 2)) (.lit 2)) =
    some (.neg (lessAt 8 (.plus (.lit 1) (.lit 2)) (.lit 2))) :=
  inferTraceProof_closedNotLess 8 _ _ 3 2 rfl rfl (by decide)

example : inferTraceProof (.closedNotLess 2 (.lit 2) (.lit 3)) = none := by
  simp [inferTraceProof, closedValue]

example : inferTraceProof (.closedNotLess 2 (.ref 0) (.lit 0)) = none := by
  simp [inferTraceProof, closedValue]

private def reflexiveRow : NFormula := .equal (.ref 0) (.ref 0)

private def zeroRowProof : TraceProof := .base (.eq (.refl (.lit 0)))
private def oneRowProof : TraceProof := .base (.eq (.refl (.lit 1)))

-- Expand the actual finite verifier equations, then close the small arithmetic
-- and syntax checks in the kernel. No native_decide or beta-table computation.
macro "check_small_trace" : tactic => `(tactic|
  simp [inferTraceProof, checkTraceChildren, inferNProof, inferAProof,
    closedValue, checkClosed, checkClosedNe, substituteNFormula, substituteA,
    lessAt, reflexiveRow, zeroRowProof, oneRowProof])

-- Bounds are inclusive: zero requires one checked row; one requires two.
example : inferTraceProof (.bounded 0 2 (.lit 0) reflexiveRow [zeroRowProof]) =
    some (boundedAt 0 2 (.lit 0) reflexiveRow) := by check_small_trace

example : inferTraceProof
    (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof, oneRowProof]) =
    some (boundedAt 0 2 (.lit 1) reflexiveRow) := by check_small_trace

example : inferTraceProof (.bounded 0 2 (.lit 0) reflexiveRow []) = none := by check_small_trace

example : inferTraceProof (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof]) = none := by check_small_trace

-- True row proofs in the wrong order still fail the exact instance checks.
example : inferTraceProof
    (.bounded 0 2 (.lit 1) reflexiveRow [oneRowProof, zeroRowProof]) = none := by check_small_trace

example : inferTraceProof
    (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof, zeroRowProof]) = none := by check_small_trace

-- Capture in the guard and an unevaluated bound are rejected.
example : inferTraceProof (.bounded 0 0 (.lit 0) reflexiveRow [zeroRowProof]) = none := by check_small_trace

example : inferTraceProof (.bounded 0 2 (.ref 1) reflexiveRow [zeroRowProof]) = none := by check_small_trace

example : inferTraceProof (.bounded 0 2 (.lit 0) reflexiveRow
    [.base (.eq (.closed (.lit 0, .lit 1)))]) = none := by check_small_trace

-- Existential introduction checks the exact substituted body, including binders.
example : inferTraceProof
    (.existsIntro 0 3 (.neg (lessAt 2 (.ref 0) (.lit 2)))
      (.closedNotLess 2 (.lit 3) (.lit 2))) =
    some (.existsReg 0 (.neg (lessAt 2 (.ref 0) (.lit 2)))) := by check_small_trace

example : inferTraceProof
    (.existsIntro 0 3 (.neg (lessAt 2 (.ref 0) (.lit 2)))
      (.closedNotLess 2 (.lit 4) (.lit 2))) = none := by check_small_trace

example : inferTraceProof
    (.existsIntro 0 3 (.existsReg 0 reflexiveRow)
      (.existsIntro 0 1 reflexiveRow oneRowProof)) =
    some (.existsReg 0 (.existsReg 0 reflexiveRow)) := by check_small_trace

-- The instance still refers to the unchanged seven-rule NProof checker.
private theorem oldZeroChecked : checkNProof 0 0 = true := by
  change checkNProof (encodeNProof (.eq (.refl (.lit 0))))
    (encodeNFormula (.equal (.lit 0) (.lit 0))) = true
  exact (checkNProof_encode _ _).2 rfl

private theorem oldFailedCheck : checkNProof 1 3 = false := by
  have h : checkNProof 1 3 ≠ true := by
    change checkNProof (encodeNProof (.neqClosed (.lit 0) (.lit 0)))
      (encodeNFormula (.neg (.equal (.lit 0) (.lit 0)))) ≠ true
    intro hcheck
    have hinfer := (checkNProof_encode _ _).1 hcheck
    simp [inferNProof, checkClosedNe, closedValue] at hinfer
  exact Bool.eq_false_iff.mpr h

example (ρ : ℕ → ℕ) : numberFormula ρ (checkerInstance 0 0) :=
  (number_checkerInstance ρ 0 0).2 oldZeroChecked

example (ρ : ℕ → ℕ) : ¬ numberFormula ρ (checkerInstance 1 3) := by
  intro h
  have hcheck := (number_checkerInstance ρ 1 3).1 h
  rw [oldFailedCheck] at hcheck
  contradiction

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    sourceView (formulaPacket s ρ (checkerInstance 0 0)) = s :=
  sourceView_formulaPacket s ρ _

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    (executionDatum compact).Admissible (formulaPacket s ρ (checkerInstance 0 0)) ↔
      (datum compact).Admissible s :=
  formulaPacket_admissible_iff s ρ _

example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).Event
      (formulaPacket s ρ (checkerInstance 0 0))
      (formulaPacket ((datum compact).successor s) ρ (checkerInstance 0 0)) :=
  (checkerInstance_reproduction s hs ρ 0 0 oldZeroChecked).2.1

-- A genuinely checked bounded certificate has the full original event for
-- every admitted source; its truth does not replace the admission premise.
example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) (boundedAt 0 2 (.lit 1) reflexiveRow) ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ)
      (boundedAt 0 2 (.lit 1) reflexiveRow) := by
  apply preparedFormula_reproduction s hs ρ
  exact inferTraceProof_sound_number
    (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof, oneRowProof]) _
    (by check_small_trace) ρ

-- The recognizer covers the actual expanded graph, without a graph whitelist.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : traceSupported uniformNProofTraceFormula = true := by decide

example : traceSupported (.neg retainedComparison) = true := by decide

example : traceSupported (boundedAt 0 0 (.lit 1) reflexiveRow) = false := by decide

example : traceSupported (boundedAt 0 2 (.ref 0) reflexiveRow) = false := by decide

-- Unsupported by the restricted completeness fragment does not mean rejected
-- by the proof calculus: the old universal rule still embeds and checks.
example : traceSupported (.neg (.existsReg 0 (.neg reflexiveRow))) = false := rfl

example : inferTraceProof (.base (.allIntro 0 (.eq (.refl (.ref 0))))) =
    some (.neg (.existsReg 0 (.neg reflexiveRow))) := by
  rw [inferTraceProof]
  rfl

-- Restricted completeness supplies a real finite certificate from a proved
-- closed formula, with the retained binder index and bounded expansion intact.
example : ∃ p : TraceProof, inferTraceProof p = some (.neg retainedComparison) := by
  apply traceSupported_complete _ (by decide) (by decide) (fun _ => 0)
  change ¬ ∃ n : ℕ, 3 + n + 1 = 2
  omega

example : ∃ p : TraceProof,
    inferTraceProof p = some (boundedAt 0 2 (.lit 1) reflexiveRow) := by
  apply traceSupported_complete _ (by decide) (by decide) (fun _ => 0)
  apply (number_boundedAt _ 0 2 (.lit 1) reflexiveRow 1 rfl (by decide)).2
  intro j _
  rfl

-- Proof/list coding recovers the actual syntax, including finite row children.
example : decodeTraceProof (encodeTraceProof
    (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof, oneRowProof])) =
    some (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof, oneRowProof]) :=
  decode_encodeTraceProof _

example : decodeTraceChildren (encodeTraceChildren [zeroRowProof, oneRowProof]) =
    some [zeroRowProof, oneRowProof] := decode_encodeTraceChildren _

example : checkTraceProofCode
    (encodeTraceProof (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof, oneRowProof]))
    (encodeNFormula (boundedAt 0 2 (.lit 1) reflexiveRow)) = true :=
  (checkTraceProofCode_encode _ _).2 (by check_small_trace)

example : checkTraceProofCode
    (encodeTraceProof (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof]))
    (encodeNFormula (boundedAt 0 2 (.lit 1) reflexiveRow)) ≠ true := by
  intro hcheck
  have hinfer := (checkTraceProofCode_encode _ _).1 hcheck
  have hfail : inferTraceProof (.bounded 0 2 (.lit 1) reflexiveRow [zeroRowProof]) = none := by
    check_small_trace
  rw [hfail] at hinfer
  contradiction

-- Exact old-checker instances have actual raw extension certificate codes.
example : ∃ qCode, checkTraceProofCode qCode
    (encodeNFormula (checkerInstance 0 0)) = true :=
  (checkerInstance_codedTrace_iff 0 0).2 oldZeroChecked

example : ¬ ∃ qCode, checkTraceProofCode qCode
    (encodeNFormula (checkerInstance 1 3)) = true := by
  intro h
  have hcheck := (checkerInstance_codedTrace_iff 1 3).1 h
  rw [oldFailedCheck] at hcheck
  contradiction

-- The actual packet contains formula code, certificate code, and every original
-- valuation entry in distinct positions, with all source content recoverable.
example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (qCode : ℕ) (φ : NFormula) :
    (traceCertificatePacket s ρ qCode φ).content (.inr 0) =
        naturalSection compact (encodeNFormula φ) ∧
    (traceCertificatePacket s ρ qCode φ).content (.inr 1) =
        naturalSection compact qCode ∧
    ∀ j, (traceCertificatePacket s ρ qCode φ).content (.inr (j + 2)) =
        naturalSection compact (ρ j) :=
  ⟨traceCertificatePacket_formula s ρ qCode φ,
    traceCertificatePacket_certificate s ρ qCode φ,
    traceCertificatePacket_valuation s ρ qCode φ⟩

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (qCode : ℕ) (φ : NFormula) :
    sourceView (traceCertificatePacket s ρ qCode φ) = s ∧
    ((executionDatum compact).Admissible (traceCertificatePacket s ρ qCode φ) ↔
      (datum compact).Admissible s) :=
  ⟨sourceView_traceCertificatePacket s ρ qCode φ,
    traceCertificatePacket_admissible_iff s ρ qCode φ⟩

example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    ∃ qCode, checkTraceProofCode qCode (encodeNFormula (checkerInstance 0 0)) = true ∧
      (executionDatum compact).Event
        (traceCertificatePacket s ρ qCode (checkerInstance 0 0))
        (traceCertificatePacket ((datum compact).successor s) ρ qCode (checkerInstance 0 0)) := by
  obtain ⟨q, hq, _, _, hevent, _⟩ := checkNProof_traceCertificateWitness s hs ρ 0 0 oldZeroChecked
  exact ⟨q, hq, hevent⟩

example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (qCode n : ℕ)
    (h : checkTraceProofCode qCode (encodeNFormula (checkerInstance 0 0)) = true) :
    (((executionDatum compact).orbit n
      (traceCertificatePacket s ρ qCode (checkerInstance 0 0))).content (.inr 1)) =
      naturalSection compact qCode :=
  (traceCertificatePacket_history s hs ρ qCode _ h n).2.2.2.1

example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (qCode : ℕ) :
    (executionDatum compact).orbit 4 (traceCertificatePacket s ρ qCode (checkerInstance 0 0)) =
      traceCertificatePacket s ρ qCode (checkerInstance 0 0) :=
  traceCertificatePacket_four_returns s hs ρ qCode _
