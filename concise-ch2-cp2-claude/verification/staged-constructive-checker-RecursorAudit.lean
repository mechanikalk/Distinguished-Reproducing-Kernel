import Lean
import Drk.Papers.Logicality.TraceProofCoding
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let names : Array Name := #[``Drk.Logicality.NativeArithmetic.TraceProof.rec,
    ``Drk.Logicality.NativeArithmetic.TraceProof.rec_1,
    ``Drk.Logicality.NativeArithmetic.lessAt,
    ``Drk.Logicality.NativeArithmetic.boundedAt,
    ``Drk.Logicality.NativeArithmetic.substituteNFormula]
  let mut rows : Array Json := #[]
  for n in names do
    let axs ← collectAxioms n
    unless axs.isEmpty do throwError "Proposed structural helper has axioms {n}: {axs}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2CheckerFoundations/recursor-helpers.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} actual structural-recursion helpers []"
