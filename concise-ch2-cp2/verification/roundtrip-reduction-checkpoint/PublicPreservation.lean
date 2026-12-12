import Lean
import FullRoundtrip
import Concise.ConstructiveFormulaRoundtrip
set_option maxHeartbeats 0
open Lean Elab Command

def mapName (n : Name) : Name :=
  (n.toString.replace "Concise.RoundtripReductionDraft." "Concise.ConstructiveRoundtrip.").toName

partial def normalizeRoundtripType : Expr → Expr
  | .const n ls => .const (mapName n) ls
  | .mdata _ b => normalizeRoundtripType b
  | .app f a => .app (normalizeRoundtripType f) (normalizeRoundtripType a)
  | .lam _ t b bi => .lam .anonymous (normalizeRoundtripType t) (normalizeRoundtripType b) bi
  | .forallE _ t b bi => .forallE .anonymous (normalizeRoundtripType t) (normalizeRoundtripType b) bi
  | .letE _ t v b nd => .letE .anonymous (normalizeRoundtripType t) (normalizeRoundtripType v) (normalizeRoundtripType b) nd
  | .proj t i b => .proj (mapName t) i (normalizeRoundtripType b)
  | e => e

run_cmd do
  let env ← getEnv
  let names : Array Name := #[`Concise.RoundtripReductionDraft.pair_left_le, `Concise.RoundtripReductionDraft.pair_right_le, `Concise.RoundtripReductionDraft.arithmetic_amgm, `Concise.RoundtripReductionDraft.quotient_upper, `Concise.RoundtripReductionDraft.newton_upper, `Concise.RoundtripReductionDraft.sqrt_iter_lower, `Concise.RoundtripReductionDraft.sqrt_iter_upper, `Concise.RoundtripReductionDraft.initial_sqrt_guess_upper, `Concise.RoundtripReductionDraft.sqrt_lower, `Concise.RoundtripReductionDraft.sqrt_upper, `Concise.RoundtripReductionDraft.sqrt_unique, `Concise.RoundtripReductionDraft.sqrt_square_band, `Concise.RoundtripReductionDraft.unpair_pair, `Concise.RoundtripReductionDraft.tagged_div, `Concise.RoundtripReductionDraft.tagged_mod, `Concise.RoundtripReductionDraft.decodeATermFuel_encode, `Concise.RoundtripReductionDraft.decodeATerm_encode, `Concise.RoundtripReductionDraft.decodeEquation_encode, `Concise.RoundtripReductionDraft.decodeNFormulaFuel_encode, `Concise.RoundtripReductionDraft.decodeNFormula_encode]
  let mut rows : Array Json := #[]
  for n in names do
    let oldName := mapName n
    let some new := env.checked.get.find? n | throwError "Missing new {n}"
    let some old := env.checked.get.find? oldName | throwError "Missing old {oldName}"
    unless normalizeRoundtripType new.type == normalizeRoundtripType old.type do throwError "Public type changed: {n}"
    unless new.levelParams == old.levelParams do throwError "Universe parameters changed: {n}"
    let axs ← collectAxioms n
    unless axs.isEmpty do throwError "New endpoint not empty: {n}"
    rows := rows.push (Json.mkObj [("new",toJson n.toString),("canonical",toJson oldName.toString),
      ("type_exact_modulo_namespace_and_bound_variable_names",toJson true),
      ("universes_exact",toJson true),("new_axioms",toJson (axs.map Name.toString)),
      ("old_axioms",toJson ((← collectAxioms oldName).map Name.toString))])
  unless rows.size == 20 do throwError "Public inventory mismatch"
  IO.FS.writeFile "/private/tmp/CH2RoundtripReduction/public-type-preservation.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} canonical public types/universes preserved, new axioms empty"
