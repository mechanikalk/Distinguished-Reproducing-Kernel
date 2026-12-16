import Lean
import DirectSoundnessDraft
import SoundnessReductionDraft
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := #["accepted_iff_infer", "arithmetic_sound", "eval_congr", "formula_congr",
    "formula_substitution", "formula_sound", "trace_sound", "check_sound", "raw_sound",
    "raw_acceptance_sound"]
  let mut rows : Array Json := #[]
  for s in names do
    let old := Name.str `Concise.DirectSoundnessDraft s
    let fresh := Name.str `Concise.SoundnessReductionDraft s
    let some a := env.checked.get.find? old | throwError "Missing predecessor {old}"
    let some b := env.checked.get.find? fresh | throwError "Missing reduced declaration {fresh}"
    unless a.type == b.type do throwError "Changed statement: {s}"
    unless a.levelParams == b.levelParams do throwError "Changed universe parameters: {s}"
    rows := rows.push (Json.mkObj [("predecessor",toJson old.toString),
      ("reduced",toJson fresh.toString),("exact_type_equal",toJson true),
      ("universe_parameters_equal",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2SoundnessReduction/signature-preservation.json" (Json.arr rows).pretty
  logInfo m!"Preserved all {rows.size} public theorem types and universes"
