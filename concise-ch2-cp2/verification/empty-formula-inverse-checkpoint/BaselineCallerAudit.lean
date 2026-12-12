import Lean
import Concise
set_option maxHeartbeats 0
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let oldNames : Array Name := #[`Concise.ConstructiveRoundtrip.arithmetic_amgm, `Concise.ConstructiveRoundtrip.arithmetic_amgm._simp_1_1, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_1, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_2, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_3, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_4, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_5, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_6, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_7, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_8, `Concise.ConstructiveRoundtrip.decodeATerm_encode, `Concise.ConstructiveRoundtrip.decodeEquation_encode, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_1, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_10, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_11, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_2, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_3, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_4, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_5, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_6, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_7, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_8, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_9, `Concise.ConstructiveRoundtrip.decodeNFormula_encode, `Concise.ConstructiveRoundtrip.initial_sqrt_guess_upper, `Concise.ConstructiveRoundtrip.initial_sqrt_guess_upper._proof_1_1, `Concise.ConstructiveRoundtrip.newton_upper, `Concise.ConstructiveRoundtrip.newton_upper._proof_1_1, `Concise.ConstructiveRoundtrip.pair_left_le, `Concise.ConstructiveRoundtrip.pair_left_le._proof_1_1, `Concise.ConstructiveRoundtrip.pair_left_le._proof_1_2, `Concise.ConstructiveRoundtrip.pair_right_le, `Concise.ConstructiveRoundtrip.pair_right_le._proof_1_1, `Concise.ConstructiveRoundtrip.pair_right_le._proof_1_2, `Concise.ConstructiveRoundtrip.quotient_upper, `Concise.ConstructiveRoundtrip.sqrt_iter_lower, `Concise.ConstructiveRoundtrip.sqrt_iter_lower._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_iter_upper, `Concise.ConstructiveRoundtrip.sqrt_lower, `Concise.ConstructiveRoundtrip.sqrt_lower._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_square_band, `Concise.ConstructiveRoundtrip.sqrt_square_band._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_square_band._proof_1_2, `Concise.ConstructiveRoundtrip.sqrt_unique, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_2, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_3, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_4, `Concise.ConstructiveRoundtrip.sqrt_upper, `Concise.ConstructiveRoundtrip.sqrt_upper._proof_1_1, `Concise.ConstructiveRoundtrip.tagged_div, `Concise.ConstructiveRoundtrip.tagged_mod, `Concise.ConstructiveRoundtrip.unpair_pair, `Concise.ConstructiveRoundtrip.unpair_pair._proof_1_1, `Concise.ConstructiveRoundtrip.unpair_pair._proof_1_2, `Concise.ConstructiveRoundtrip.unpair_pair._proof_1_3]
  let removed : Array Name := #[`Concise.ConstructiveRoundtrip.arithmetic_amgm._simp_1_1, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_1, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_2, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_3, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_4, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_5, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_6, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_7, `Concise.ConstructiveRoundtrip.decodeATermFuel_encode._proof_1_8, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_1, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_10, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_11, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_2, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_3, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_4, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_5, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_6, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_7, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_8, `Concise.ConstructiveRoundtrip.decodeNFormulaFuel_encode._proof_1_9, `Concise.ConstructiveRoundtrip.initial_sqrt_guess_upper._proof_1_1, `Concise.ConstructiveRoundtrip.newton_upper._proof_1_1, `Concise.ConstructiveRoundtrip.pair_left_le._proof_1_1, `Concise.ConstructiveRoundtrip.pair_left_le._proof_1_2, `Concise.ConstructiveRoundtrip.pair_right_le._proof_1_1, `Concise.ConstructiveRoundtrip.pair_right_le._proof_1_2, `Concise.ConstructiveRoundtrip.sqrt_iter_lower._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_lower._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_square_band._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_square_band._proof_1_2, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_1, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_2, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_3, `Concise.ConstructiveRoundtrip.sqrt_unique._proof_1_4, `Concise.ConstructiveRoundtrip.sqrt_upper._proof_1_1, `Concise.ConstructiveRoundtrip.unpair_pair._proof_1_1, `Concise.ConstructiveRoundtrip.unpair_pair._proof_1_2, `Concise.ConstructiveRoundtrip.unpair_pair._proof_1_3]
  let mut localCount := 0
  let mut ownerCount := 0
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    let moduleText := owner.toString
    unless moduleText == "Concise" || moduleText.startsWith "Concise." || moduleText.startsWith "Drk." do continue
    localCount := localCount+1
    if owner == `Concise.ConstructiveFormulaRoundtrip then
      ownerCount := ownerCount+1
      unless oldNames.contains name do throwError "Unknown baseline inverse declaration {name}"
      continue
    let body := match info with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for (label,refs) in [("type",info.type.getUsedConstants),("body",body)] do
      for ref in refs do
        if removed.contains ref then throwError "Outside caller of removed helper {name} → {ref}"
        if oldNames.contains ref then
          rows := rows.push (Json.mkObj [("caller",toJson name.toString),
            ("module",toJson moduleText),("kind",toJson label),("target",toJson ref.toString)])
  unless ownerCount == 58 do throwError "Baseline inventory changed {ownerCount}"
  IO.FS.writeFile "/private/tmp/CH2RoundtripCanonical/compiled-caller-guard.json"
    (Json.mkObj [("imported_local_declarations_scanned",toJson localCount),
      ("old_owned_declarations",toJson ownerCount),
      ("removed_generated_helpers",toJson (removed.map Name.toString)),
      ("outside_calls_to_removed",toJson (0:Nat)),("outside_calls_to_retained",Json.arr rows)]).pretty
  logInfo m!"Scanned {localCount} imported local declarations; no outside caller of 38 generated helpers"
