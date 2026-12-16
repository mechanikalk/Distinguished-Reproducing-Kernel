import Drk.Papers.Logicality

-- Every explicit theorem added in this self-representation stage.

-- KernelOrbit
#print axioms Drk.Logicality.Datum.orbit_validFrame_iff
#print axioms Drk.Logicality.Datum.admissible_iff_kernelIn_eq_basis_of_validFrame
#print axioms Drk.Logicality.Datum.successor_kernelIn_eq_basis_iff
#print axioms Drk.Logicality.Datum.successor_kernelIn_ne_basis_iff
#print axioms Drk.Logicality.Datum.orbit_kernelIn_eq_basis_iff
#print axioms Drk.Logicality.Datum.orbit_kernelIn_ne_basis_iff

-- ReproductiveSatisfaction
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_iff_admissible
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_prepare_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_prepare_specification_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_event_witness_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_successor_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_event_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_orbit_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_history
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_prepare_full_source
#print axioms Drk.Logicality.NativeArithmetic.reproductiveFormulaHolds_prepare_no_promotion
#print axioms Drk.Logicality.NativeArithmetic.wrongKernel_reproductiveFormula_no_promotion
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_iff_admissible
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_packet_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_event_witness_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_successor_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_event_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_orbit_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_history
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_packet_no_promotion
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_traceCertificatePacket_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductiveStoredFormulaHolds_checked_packet_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductive_checkerInstance_certificate_iff
#print axioms Drk.Logicality.NativeArithmetic.reproductive_traceCertificatePacket_history

-- TraceConstructorGraphs
#print axioms Drk.Logicality.NativeArithmetic.encodeNFormula_lessAt
#print axioms Drk.Logicality.NativeArithmetic.encodeNFormula_boundedAt
#print axioms Drk.Logicality.NativeArithmetic.number_lessAtCodeFormula
#print axioms Drk.Logicality.NativeArithmetic.number_boundedAtCodeFormula
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_lessAtCodeFormula
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_boundedAtCodeFormula
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_lessAtCodeFormula
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_boundedAtCodeFormula

-- TraceProofCanonical
#print axioms Drk.Logicality.NativeArithmetic.traceCoding_surjective
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_surjective
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceChildren_surjective
#print axioms Drk.Logicality.NativeArithmetic.decodeTraceProof_total
#print axioms Drk.Logicality.NativeArithmetic.decodeTraceChildren_total
#print axioms Drk.Logicality.NativeArithmetic.encode_decodeTraceProof
#print axioms Drk.Logicality.NativeArithmetic.encode_decodeTraceChildren
#print axioms Drk.Logicality.NativeArithmetic.decodeTraceProof_iff
#print axioms Drk.Logicality.NativeArithmetic.decodeTraceChildren_iff
#print axioms Drk.Logicality.NativeArithmetic.traceProofCheckingCode_encode
#print axioms Drk.Logicality.NativeArithmetic.traceProofCheckingCode_eq_succ_iff
#print axioms Drk.Logicality.NativeArithmetic.checkTraceProofCode_encoded_iff
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_conj_left_lt
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_conj_right_lt
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_disjLeft_lt
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_disjRight_lt
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_existsIntro_lt
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceChildren_bounded_lt
#print axioms Drk.Logicality.NativeArithmetic.encodeTraceProof_lt_encodeTraceChildren_of_mem
#print axioms Drk.Logicality.NativeArithmetic.traceChildrenPath_reconstruct
#print axioms Drk.Logicality.NativeArithmetic.traceChildrenChain_sound
#print axioms Drk.Logicality.NativeArithmetic.traceChildrenChain_exists

-- TraceProofRows
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofBaseCall
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofBaseRow
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofLessCodeCall
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofBoundCodeCall
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofChildSubstitutionCall
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofNotLessRow
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofChainRow
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofChainFormula
#print axioms Drk.Logicality.NativeArithmetic.number_traceProofBoundRow

-- UniformTraceProof
#print axioms Drk.Logicality.NativeArithmetic.traceProofRuleFormula_checked
#print axioms Drk.Logicality.NativeArithmetic.number_uniformTraceProofFormula_table
#print axioms Drk.Logicality.NativeArithmetic.uniformTraceProofTable_checked
#print axioms Drk.Logicality.NativeArithmetic.uniformTraceProofFormula_sound
#print axioms Drk.Logicality.NativeArithmetic.traceProofRuleFormula_complete
#print axioms Drk.Logicality.NativeArithmetic.uniformTraceProofTable_exists
#print axioms Drk.Logicality.NativeArithmetic.number_uniformTraceProofFormula
#print axioms Drk.Logicality.NativeArithmetic.native_uniformTraceProofFormula
#print axioms Drk.Logicality.NativeArithmetic.uniformTraceProofFormula_reproduction

-- TraceSelfRepresentation
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_uniformTraceProofFormula
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_uniformTraceProofFormula
#print axioms Drk.Logicality.NativeArithmetic.number_traceCheckerInstance
#print axioms Drk.Logicality.NativeArithmetic.traceCheckerInstance_closed
#print axioms Drk.Logicality.NativeArithmetic.traceSupported_traceCheckerInstance
#print axioms Drk.Logicality.NativeArithmetic.traceCheckerInstance_coded_iff
#print axioms Drk.Logicality.NativeArithmetic.native_traceCheckerInstance
#print axioms Drk.Logicality.NativeArithmetic.stored_traceCheckerInstance_iff
#print axioms Drk.Logicality.NativeArithmetic.traceSelfRepresentation_reproductiveWitness
#print axioms Drk.Logicality.NativeArithmetic.traceSelfRepresentation_history

-- GodelTraceIncompleteness
#print axioms Drk.Logicality.NativeArithmetic.number_unprovableTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.number_godelTraceFormula_iff
#print axioms Drk.Logicality.NativeArithmetic.godelTraceFormula_unprovable
#print axioms Drk.Logicality.NativeArithmetic.godelTraceFormula_true
#print axioms Drk.Logicality.NativeArithmetic.godelTraceFormula_neg_unprovable
#print axioms Drk.Logicality.NativeArithmetic.godelTraceFormula_no_inference
#print axioms Drk.Logicality.NativeArithmetic.formulaRegisters_unprovableTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.godelTraceFormula_closed
#print axioms Drk.Logicality.NativeArithmetic.native_godelTraceFormula
#print axioms Drk.Logicality.NativeArithmetic.storedTraceFormulaUnprovable_packet_iff
#print axioms Drk.Logicality.NativeArithmetic.storedTraceGodelWitness_packet
#print axioms Drk.Logicality.NativeArithmetic.traceGodelWitness_reproduction
#print axioms Drk.Logicality.NativeArithmetic.traceGodelWitness_history
#print axioms Drk.Logicality.NativeArithmetic.traceGodelWitness_four_returns
#print axioms Drk.Logicality.NativeArithmetic.traceGodelWitness_no_promotion
#print axioms Drk.Logicality.NativeArithmetic.reproductive_traceGodelWitness_iff

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor

-- All seven actual TraceProof rules enter the same arithmetic graph. These
-- checks use the proved graph bridge, not evaluation of enormous beta codes.
private def zeroFormula : NFormula := .equal (.lit 0) (.lit 0)
private def oneFormula : NFormula := .equal (.lit 1) (.lit 1)
private def falseFormula : NFormula := .equal (.lit 0) (.lit 1)
private def reflexiveRow : NFormula := .equal (.ref 0) (.ref 0)
private def zeroProof : TraceProof := .base (.eq (.refl (.lit 0)))
private def oneProof : TraceProof := .base (.eq (.refl (.lit 1)))

private def ownGraphEnvironment (p : TraceProof) (φ : NFormula) : ℕ → ℕ
  | 0 => encodeTraceProof p
  | 1 => encodeNFormula φ
  | _ => 0

private theorem acceptedOwnGraph (p : TraceProof) (φ : NFormula)
    (h : inferTraceProof p = some φ) :
    numberFormula (ownGraphEnvironment p φ) uniformTraceProofFormula := by
  apply (number_uniformTraceProofFormula _).2
  exact (checkTraceProofCode_encode p φ).2 h

private theorem rejectedOwnGraph (p : TraceProof) (φ : NFormula)
    (h : inferTraceProof p = none) :
    ¬ numberFormula (ownGraphEnvironment p φ) uniformTraceProofFormula := by
  intro hg
  have hp := (checkTraceProofCode_encode p φ).1 ((number_uniformTraceProofFormula _).1 hg)
  rw [h] at hp
  contradiction

macro "check_small_self_trace" : tactic => `(tactic|
  simp [inferTraceProof, checkTraceChildren, inferNProof, inferAProof,
    closedValue, checkClosed, checkClosedNe, substituteNFormula, substituteA,
    lessAt, reflexiveRow, zeroProof, oneProof, zeroFormula, oneFormula, falseFormula])

example : numberFormula (ownGraphEnvironment zeroProof zeroFormula)
    uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

example : numberFormula
    (ownGraphEnvironment (.closedNotLess 2 (.lit 3) (.lit 2))
      (.neg (lessAt 2 (.lit 3) (.lit 2)))) uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

example : numberFormula
    (ownGraphEnvironment (.conj zeroProof oneProof) (.conj zeroFormula oneFormula))
    uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

example : numberFormula
    (ownGraphEnvironment (.disjLeft zeroProof falseFormula) (.disj zeroFormula falseFormula))
    uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

example : numberFormula
    (ownGraphEnvironment (.disjRight falseFormula oneProof) (.disj falseFormula oneFormula))
    uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

example : numberFormula
    (ownGraphEnvironment (.existsIntro 0 1 reflexiveRow oneProof) (.existsReg 0 reflexiveRow))
    uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

example : numberFormula
    (ownGraphEnvironment (.bounded 0 2 (.lit 1) reflexiveRow [zeroProof, oneProof])
      (boundedAt 0 2 (.lit 1) reflexiveRow)) uniformTraceProofFormula := by
  apply acceptedOwnGraph
  check_small_self_trace

-- An inferred formula with code zero is positive result one, not rejection.
example : traceProofCheckingCode (encodeTraceProof zeroProof) = 1 := by
  rw [traceProofCheckingCode_encode]
  have hp : inferTraceProof zeroProof = some zeroFormula := by check_small_self_trace
  rw [hp]
  rfl

example : traceProofCheckingCode
    (encodeTraceProof (.base (.eq (.closed (.lit 0, .lit 1))))) = 0 := by
  rw [traceProofCheckingCode_encode]
  have hp : inferTraceProof (.base (.eq (.closed (.lit 0, .lit 1)))) = none := by
    check_small_self_trace
  rw [hp]

example : ¬ numberFormula
    (ownGraphEnvironment (.base (.eq (.closed (.lit 0, .lit 1)))) falseFormula)
    uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

-- A valid derivation cannot certify a different (also true) conclusion.
example : ¬ numberFormula (ownGraphEnvironment zeroProof oneFormula)
    uniformTraceProofFormula := by
  intro hg
  have hi := (checkTraceProofCode_encode zeroProof oneFormula).1
    ((number_uniformTraceProofFormula _).1 hg)
  have hz : inferTraceProof zeroProof = some zeroFormula := by check_small_self_trace
  rw [hz] at hi
  exact (by decide : zeroFormula ≠ oneFormula) (Option.some.inj hi)

example : ¬ numberFormula
    (ownGraphEnvironment (.closedNotLess 2 (.lit 2) (.lit 3))
      (.neg (lessAt 2 (.lit 2) (.lit 3)))) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.closedNotLess 2 (.ref 0) (.lit 0))
      (.neg (lessAt 2 (.ref 0) (.lit 0)))) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

-- Inclusive length, ordered instances, binder freshness, and actual closed
-- bound evaluation are enforced by the same checker graph.
example : ¬ numberFormula
    (ownGraphEnvironment (.bounded 0 2 (.lit 0) reflexiveRow [])
      (boundedAt 0 2 (.lit 0) reflexiveRow)) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.bounded 0 2 (.lit 0) reflexiveRow [zeroProof, oneProof])
      (boundedAt 0 2 (.lit 0) reflexiveRow)) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.bounded 0 2 (.lit 1) reflexiveRow [oneProof, zeroProof])
      (boundedAt 0 2 (.lit 1) reflexiveRow)) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.bounded 0 2 (.lit 1) reflexiveRow [zeroProof, zeroProof])
      (boundedAt 0 2 (.lit 1) reflexiveRow)) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.bounded 0 0 (.lit 0) reflexiveRow [zeroProof])
      (boundedAt 0 0 (.lit 0) reflexiveRow)) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.bounded 0 2 (.ref 3) reflexiveRow [zeroProof])
      (boundedAt 0 2 (.ref 3) reflexiveRow)) uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

example : ¬ numberFormula
    (ownGraphEnvironment (.existsIntro 0 1 reflexiveRow zeroProof) (.existsReg 0 reflexiveRow))
    uniformTraceProofFormula := by
  apply rejectedOwnGraph
  check_small_self_trace

-- Retained binder 2 remains in the arithmetic constructor graph, even when
-- substitution makes every arithmetic term closed.
example : substituteNFormula 1 2 (substituteNFormula 0 3
    (lessFormula (.ref 0) (.ref 1))) = lessAt 2 (.lit 3) (.lit 2) := rfl

example : lessAtCode 2 (encodeATerm (.lit 3)) (encodeATerm (.lit 2)) ≠
    encodeNFormula (lessFormula (.lit 3) (.lit 2)) := by decide

example : numberFormula
    (fun
      | 0 => 2
      | 1 => encodeATerm (.lit 3)
      | 2 => encodeATerm (.lit 2)
      | 3 => encodeNFormula (lessAt 2 (.lit 3) (.lit 2))
      | _ => 0) lessAtCodeFormula := by
  rw [number_lessAtCodeFormula]
  exact encodeNFormula_lessAt 2 (.lit 3) (.lit 2)

example : numberFormula
    (fun
      | 0 => 0
      | 1 => 2
      | 2 => encodeATerm (.lit 1)
      | 3 => encodeNFormula reflexiveRow
      | 4 => encodeNFormula (boundedAt 0 2 (.lit 1) reflexiveRow)
      | _ => 0)
    boundedAtCodeFormula := by
  rw [number_boundedAtCodeFormula]
  exact encodeNFormula_boundedAt 0 2 (.lit 1) reflexiveRow

-- Exact finite tail chains are tested by their proved beta lookup; no unbeta
-- computation is performed. The single zero proof has encoded list [1,0].
private theorem betaAt (values : List ℕ) (j : ℕ) (h : j < values.length) :
    Nat.beta (traceSequenceCode values) j = values[j] :=
  traceSequenceCode_lookup values ⟨j, h⟩

private theorem oneChildChain :
    TraceChildrenChain (traceSequenceCode [1]) (traceSequenceCode [1, 0])
      1 0 (encodeNFormula reflexiveRow) 1 := by
  refine ⟨betaAt [1, 0] 0 (by decide), betaAt [1, 0] 1 (by decide), ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  refine ⟨0, 0, ?_, betaAt [1, 0] 1 (by decide), ?_⟩
  · simpa only [Nat.pair] using betaAt [1, 0] 0 (by decide)
  · rw [betaAt [1] 0 (by decide)]
    change 1 = formulaSubstitutionValue 0 0 (encodeNFormula reflexiveRow) + 1
    rw [formulaSubstitutionValue_encode]
    rfl

example : TraceChildrenChain (traceSequenceCode [1]) (traceSequenceCode [1, 0])
    1 0 (encodeNFormula reflexiveRow) 1 := oneChildChain

example : ¬ TraceChildrenChain (traceSequenceCode [1]) (traceSequenceCode [1, 1])
    1 0 (encodeNFormula reflexiveRow) 1 := by
  intro h
  have hend := h.2.1
  rw [betaAt [1, 1] 1 (by decide)] at hend
  contradiction

example : ¬ TraceChildrenChain (traceSequenceCode [1]) (traceSequenceCode [1, 0])
    2 0 (encodeNFormula reflexiveRow) 1 := by
  intro h
  have hstart := h.1
  rw [betaAt [1, 0] 0 (by decide)] at hstart
  contradiction

example : ¬ TraceChildrenChain (traceSequenceCode [1]) (traceSequenceCode [1, 0])
    1 0 (encodeNFormula reflexiveRow) 0 := by
  intro h
  have hend := h.2.1
  rw [betaAt [1, 0] 0 (by decide)] at hend
  contradiction

example : ¬ TraceChildrenChain (traceSequenceCode [1]) (traceSequenceCode [1, 0, 0])
    1 0 (encodeNFormula reflexiveRow) 2 := by
  intro h
  obtain ⟨head, tail, hp, _, _⟩ := h.2.2 1 (by decide)
  rw [betaAt [1, 0, 0] 1 (by decide)] at hp
  change (0 : ℕ) = Nat.pair head tail + 1 at hp
  omega

example : ¬ TraceChildrenChain (traceSequenceCode [0]) (traceSequenceCode [1, 0])
    1 0 (encodeNFormula reflexiveRow) 1 := by
  intro h
  obtain ⟨head, tail, hp, _, hv⟩ := h.2.2 0 (by decide)
  rw [betaAt [1, 0] 0 (by decide)] at hp
  change 1 = Nat.pair head tail + 1 at hp
  have hp0 : Nat.pair head tail = 0 := by omega
  have hh : head = 0 := by have := Nat.left_le_pair head tail; omega
  subst head
  rw [betaAt [0] 0 (by decide)] at hv
  change (0 : ℕ) = formulaSubstitutionValue 0 0 (encodeNFormula reflexiveRow) + 1 at hv
  omega

example : numberFormula
    (fun
      | 2 => 0
      | 5 => encodeNFormula reflexiveRow
      | 6 => 1
      | 7 => traceSequenceCode [1, 0]
      | 8 => 0
      | 15 => traceSequenceCode [1]
      | _ => 0)
    traceProofChainFormula := by
  rw [number_traceProofChainFormula]
  refine ⟨oneChildChain.1, oneChildChain.2.1, ?_⟩
  intro j hj
  exact oneChildChain.2.2 j (by simpa using Nat.lt_succ_of_le hj)

-- Exact own-checker instances have actual coded certificates in that SAME
-- checker. The proof uses certificate existence, not an extracted search.
example : ∃ q, checkTraceProofCode q
    (encodeNFormula (traceCheckerInstance (encodeTraceProof zeroProof)
      (encodeNFormula zeroFormula))) = true := by
  apply (traceCheckerInstance_coded_iff _ _).2
  apply (checkTraceProofCode_encode _ _).2
  check_small_self_trace

example : ¬ ∃ q, checkTraceProofCode q
    (encodeNFormula (traceCheckerInstance
      (encodeTraceProof (.base (.eq (.closed (.lit 0, .lit 1)))))
      (encodeNFormula falseFormula))) = true := by
  intro h
  have hi := (checkTraceProofCode_encode _ _).1 ((traceCheckerInstance_coded_iff _ _).1 h)
  have hn : inferTraceProof (.base (.eq (.closed (.lit 0, .lit 1)))) = none := by
    check_small_self_trace
  rw [hn] at hi
  contradiction

-- The valid-frame premise is explicit, including when the source kernel is
-- wrong. No source-admission assumption is substituted for this premise.
example (D : Datum) (s : D.State) (hf : ValidFrame s)
    (hk : s.kernelIn ≠ D.basis) (n : ℕ) :
    ValidFrame (D.orbit n s) ∧ (D.orbit n s).kernelIn ≠ D.basis :=
  ⟨(D.orbit_validFrame_iff s n).2 hf, (D.orbit_kernelIn_ne_basis_iff s hf n).2 hk⟩

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    ReproductiveFormulaHolds (prepareRegisters s ρ) zeroFormula ↔
      (datum compact).Admissible s := by
  rw [reproductiveFormulaHolds_prepare_iff]
  exact and_iff_left rfl

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    ¬ ReproductiveFormulaHolds (prepareRegisters s ρ) falseFormula := by
  rw [reproductiveFormulaHolds_prepare_iff]
  intro h
  have hf : (0 : ℕ) = 1 := h.2
  contradiction

example {compact : Bool} (s : (datum compact).State)
    (hs : ¬ (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    ¬ ReproductiveStoredFormulaHolds
      ((executionDatum compact).orbit n (formulaPacket s ρ zeroFormula)) :=
  reproductiveStoredFormulaHolds_packet_no_promotion s hs ρ _ n

-- The actual certificate slot participates in the interpreted environment;
-- swapping it for the original valuation zero would change this open formula.
example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    ReproductiveStoredFormulaHolds
      (traceCertificatePacket s ρ 7 (.equal (.ref 0) (.lit 7))) ↔
      (datum compact).Admissible s := by
  rw [reproductiveStoredFormulaHolds_traceCertificatePacket_iff]
  exact and_iff_left rfl

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    ReproductiveStoredFormulaHolds
      (traceCertificatePacket s ρ 7 (.equal (.ref 1) (.lit 5))) ↔
      (datum compact).Admissible s ∧ ρ 0 = 5 := by
  rw [reproductiveStoredFormulaHolds_traceCertificatePacket_iff]
  rfl

example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    ∃ q, checkTraceProofCode q
      (encodeNFormula (traceCheckerInstance (encodeTraceProof zeroProof)
        (encodeNFormula zeroFormula))) = true ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n (traceCertificatePacket s ρ q
          (traceCheckerInstance (encodeTraceProof zeroProof) (encodeNFormula zeroFormula))))
        ((executionDatum compact).orbit (n + 1) (traceCertificatePacket s ρ q
          (traceCheckerInstance (encodeTraceProof zeroProof) (encodeNFormula zeroFormula)))) ∧
      StoredFormulaHolds ((executionDatum compact).orbit n (traceCertificatePacket s ρ q
        (traceCheckerInstance (encodeTraceProof zeroProof) (encodeNFormula zeroFormula)))) ∧
      (((executionDatum compact).orbit n (traceCertificatePacket s ρ q
        (traceCheckerInstance (encodeTraceProof zeroProof) (encodeNFormula zeroFormula)))).content
          (.inr 1) = naturalSection compact q) := by
  apply traceSelfRepresentation_history s hs ρ _ _ n
  apply (checkTraceProofCode_encode _ _).2
  check_small_self_trace

-- The diagonal belongs to the new checker itself. Nonderivability follows
-- from its proved soundness and fixed point, never constructor-tag rejection.
example : formulaRegisters godelTraceFormula = ∅ := godelTraceFormula_closed

example (p : ℕ) : checkTraceProofCode p (encodeNFormula godelTraceFormula) ≠ true :=
  fun h => godelTraceFormula_unprovable ⟨p, h⟩

example (p : ℕ) : checkTraceProofCode p (encodeNFormula (.neg godelTraceFormula)) ≠ true :=
  fun h => godelTraceFormula_neg_unprovable ⟨p, h⟩

example (ρ : ℕ → ℕ) : numberFormula ρ godelTraceFormula := godelTraceFormula_true ρ

example {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    (ReproductiveStoredFormulaHolds (formulaPacket s ρ godelTraceFormula) ∧
      StoredTraceGodelWitness (formulaPacket s ρ godelTraceFormula)) ↔
      (datum compact).Admissible s := reproductive_traceGodelWitness_iff s ρ

example {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) :
    (executionDatum compact).orbit 4 (formulaPacket s ρ godelTraceFormula) =
      formulaPacket s ρ godelTraceFormula := traceGodelWitness_four_returns s hs ρ

example {compact : Bool} (s : (datum compact).State)
    (hs : ¬ (datum compact).Admissible s) (ρ : ℕ → ℕ) (n : ℕ) :
    StoredTraceGodelWitness ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula)) ∧
    ¬ (executionDatum compact).Admissible
      ((executionDatum compact).orbit n (formulaPacket s ρ godelTraceFormula)) :=
  traceGodelWitness_no_promotion s hs ρ n
