import Concise.NativeFiniteSumSemantics
import Concise.NativeUniquePairInterpretation

/-! Finite-sum rows range over actual scalar sections, and the conclusion is
equality of entire section sums. Arbitrary nonscalar sections are not collapsed
to their value at the origin. -/
noncomputable section
namespace Concise.NativeFiniteSumInterpretation
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeGeometryCore NativeGeometryPacket NativeGeometryInterpretation
open NativeUniquePairInterpretation NativeFiniteSumCore

def NativeRow (compact : Bool) := Nat → {f : sectionSpan compact // ScalarSection f}

def nativeRow (compact : Bool) (σ : Nat → ℂ) : NativeRow compact :=
  fun i => ⟨scalarSection compact (σ i), ⟨σ i, rfl⟩⟩

def readRow {compact : Bool} (row : NativeRow compact) : Nat → ℂ :=
  fun i => readOrigin (row i).val

theorem readRow_nativeRow (compact : Bool) (σ : Nat → ℂ) :
    readRow (nativeRow compact σ) = σ := by
  funext i
  exact readOrigin_scalarSection compact (σ i)

theorem row_section {compact : Bool} (row : NativeRow compact) (i : Nat) :
    (row i).val = scalarSection compact (readRow row i) := by
  obtain ⟨c, hc⟩ := (row i).property
  simp only [readRow, hc, readOrigin_scalarSection]

def writeRow {compact : Bool} : List Nat → (executionDatum compact).State →
    NativeRow compact → (executionDatum compact).State
  | [], t, _ => t
  | i :: is, t, row => writeRow is (writeNative t i (row i).val) row

theorem scalarValues_writeRow {compact : Bool} (binders : List Nat)
    (t : (executionDatum compact).State) (row : NativeRow compact) :
    scalarValues (writeRow binders t row) =
      NativeFiniteSumSemantics.instantiate binders (scalarValues t) (readRow row) := by
  induction binders generalizing t with
  | nil => rfl
  | cons i is ih =>
    rw [writeRow, ih, row_section row i, scalarValues_write]
    rfl

def evalNativeSum {compact : Bool} (binders : List Nat)
    (t : (executionDatum compact).State) (term : NativeGeometryCore.Term) :
    List (NativeRow compact) → sectionSpan compact
  | [] => scalarSection compact 0
  | row :: rows => evalNativeTerm (writeRow binders t row) term + evalNativeSum binders t term rows

theorem sum_meaning {compact : Bool} (binders : List Nat) (t : (executionDatum compact).State)
    (term : NativeGeometryCore.Term) (rows : List (NativeRow compact)) :
    evalNativeSum binders t term rows = scalarSection compact
      (NativeFiniteSumSemantics.evalSum binders (scalarValues t) term (rows.map readRow)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [evalNativeSum, List.map_cons, NativeFiniteSumSemantics.evalSum,
      term_meaning, scalarValues_writeRow, ih, scalarSection_add]

def NativeMatrix {compact : Bool} (p : Problem) (t : (executionDatum compact).State) : Prop :=
  NativeGuards t p.guards ∧ NativeEquations t p.premises →
    ∀ rows, evalNativeSum p.binders t p.left rows = evalNativeSum p.binders t p.right rows

def NativeProblem {compact : Bool} (p : Problem) (t : (executionDatum compact).State) : Prop :=
  allNativeParameters p.parameters (NativeMatrix p) t

theorem matrix_meaning {compact : Bool} (p : Problem) (t : (executionDatum compact).State) :
    NativeMatrix p t ↔ NativeFiniteSumSemantics.evalMatrix p (scalarValues t) := by
  unfold NativeMatrix NativeFiniteSumSemantics.evalMatrix
  rw [guards_meaning, equations_meaning]
  apply imp_congr_right
  intro _
  constructor
  · intro h rows
    have he := h (rows.map (nativeRow compact))
    rw [sum_meaning, sum_meaning] at he
    have hm : (rows.map (nativeRow compact)).map readRow = rows := by
      simp only [List.map_map, Function.comp_def, readRow_nativeRow]
      exact List.map_id rows
    rw [hm] at he
    exact scalarSection_injective compact he
  · intro h rows
    rw [sum_meaning, sum_meaning, h]

theorem problem_meaning {compact : Bool} (p : Problem) (t : (executionDatum compact).State) :
    NativeProblem p t ↔ NativeFiniteSumSemantics.evalProblem p (scalarValues t) :=
  parameters_meaning p.parameters (NativeMatrix p)
    (NativeFiniteSumSemantics.evalMatrix p) (matrix_meaning p) t

theorem problem_packet_view {compact : Bool} (p : Problem) (s : (datum compact).State)
    (ρ : Nat → ℂ) (q n : Nat) :
    NativeProblem p (valuationView (packet s ρ q n)) ↔
      NativeFiniteSumSemantics.evalProblem p ρ := by
  rw [valuationView_packet, problem_meaning, scalarValues_prepare]

end Concise.NativeFiniteSumInterpretation
