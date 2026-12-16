import Concise
import Lean

open Lean Elab Command in
run_cmd do
  for (name, info) in (← getEnv).constants.toList do
    if (Name.mkSimple "Concise").isPrefixOf name then
      match info with
      | .thmInfo _ => logInfo m!"CONCISE_THEOREM {name}"
      | _ => pure ()
