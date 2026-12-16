import Lean
import Concise.RadialMoment
open Lean Elab Command
run_cmd do
 let env ← getEnv
 let mut rows : Array Json := #[]
 for (n, _) in env.constants.toList do
  let some idx := env.getModuleIdxFor? n | continue
  if env.header.moduleNames[idx]! == `Concise.RadialMoment then
   rows := rows.push (toJson n.toString)
 IO.FS.writeFile "/private/tmp/CH2RadialMomentIntegration/census.json" (Json.arr rows).pretty
 logInfo m!"Census: {rows.size}"
