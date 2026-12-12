import Lean
import FullRoundtrip
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := #[`PointwiseSqrt, `ConstructiveDivision, `ConstructiveBounds, `Amgm,
    `ConstructiveSqrt, `SqrtEntry, `ConstructiveShift, `ConstructiveLog2,
    `PairingBounds, `PairingInverse, `FullRoundtrip]
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "other"))])
  unless rows.size == 61 do throwError "Inventory changed"
  IO.FS.writeFile "/private/tmp/CH2RoundtripReduction/ownership.json" (Json.arr rows).pretty
  logInfo m!"Recorded all {rows.size} compiled owners"
