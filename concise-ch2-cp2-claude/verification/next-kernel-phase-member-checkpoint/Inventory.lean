import PhasePairingMember
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `PhasePairingMember then some n else none).toArray.qsort Name.lt
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-kernel-pairing/phase-member/preaudit-inventory.json" (Json.pretty <| toJson (names.map Name.toString))
