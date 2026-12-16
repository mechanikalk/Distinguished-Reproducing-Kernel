import NativeSectionCompletion
import Lean

/-! Inspect the compiled import closure of the exact new core entrypoint. Owned
axioms are audited separately for each mathematical package. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let required := #["NativeCauchyInverseEstimates", "NativeCauchyInverseSequences", "NativeCauchyScalarField", "NativeCauchyScalarInverse", "NativeCauchyScalarOperations", "NativeCauchyScalarPositive", "NativeCauchyScalarQuotient", "NativeCauchyScalarRing", "NativeCauchyScalars", "NativeCauchyTotalInverseValues", "NativeCompletedDatumBridge", "NativeCompletedPointGeometry", "NativeHyperbolicBallSymmetry", "NativeHyperbolicGramAlgebra", "NativeHyperbolicGramRadical", "NativeHyperbolicSectionCarrier", "NativeHyperbolicSectionPairing", "NativeHyperbolicSectionPositive", "NativeHyperbolicSectionSymmetry"]
  unless required.all modules.contains do throwError "A required foundation module is absent"
  let report := Json.mkObj [("status", toJson "passed"),
    ("Mathlib_Drk_imports_absent", toJson true), ("actual_imports", toJson modules),
    ("required_modules", toJson required),
    ("scope", toJson "Exact compiled core import closure, including Lean for this audit; mathematical owner axiom inventories are separate.")]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-section-completion/entrypoint-imports.json" report.pretty
  logInfo m!"Verified {required.size} required modules; {modules.size} imports, none Mathlib or Drk"
