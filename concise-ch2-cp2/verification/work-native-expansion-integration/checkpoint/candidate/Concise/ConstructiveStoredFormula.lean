import Concise.ConstructiveFormulaDecoder
import Drk.Papers.Logicality.ReproductiveSatisfaction

/-!
Stored syntax uses the constructive formula decoder on the actual numeral
section. The complete original packet view, native interpretation and
reproductive condition are retained. Universal decoder equality proves exact
equivalence to the inherited predicates; no truth bit or new admission rule is
introduced. These geometric predicates still use their existing semantic
foundations, even though the decoder executable has an empty axiom list.
-/
noncomputable section
namespace Concise.ConstructiveStoredFormula
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

def storedHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ n φ, t.content (.inr 0) = naturalSection compact n ∧
    ConstructiveCodecs.decodeNFormula n = some φ ∧ NativeFormula (formulaPacketView t) φ

def reproductiveHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  (executionDatum compact).Reproduces t ∧ storedHolds t

/-- The actual stored section and its full interpretation are unchanged. -/
theorem storedHolds_iff {compact : Bool} (t : (executionDatum compact).State) :
    storedHolds t ↔ StoredFormulaHolds t := by
  simp only [storedHolds, StoredFormulaHolds, ConstructiveCodecs.decodeNFormula_eq]

/-- The same complete reproductive event is required on both sides. -/
theorem reproductiveHolds_iff {compact : Bool} (t : (executionDatum compact).State) :
    reproductiveHolds t ↔ ReproductiveStoredFormulaHolds t := by
  simp only [reproductiveHolds, ReproductiveStoredFormulaHolds, storedHolds_iff]

end Concise.ConstructiveStoredFormula
