import Lean
import ScopeCompletenessDraft
set_option maxHeartbeats 0
open Lean
private partial def normType : Expr → Expr
  | .forallE _ t b i => .forallE Name.anonymous (normType t) (normType b) i
  | .lam _ t b i => .lam Name.anonymous (normType t) (normType b) i
  | .letE _ t v b n => .letE Name.anonymous (normType t) (normType v) (normType b) n
  | .app a b => .app (normType a) (normType b)
  | .mdata _ e => normType e
  | .proj n i e => .proj n i (normType e)
  | e => e
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names : Array Name := #[`Concise.ConstructiveScope.Supported,`Concise.ConstructiveScope.supported_of_check,`Concise.ConstructiveScope.check_of_supported,`Concise.ConstructiveScope.remove_append,`Concise.ConstructiveScope.remove_absent,`Concise.ConstructiveScope.remove_idempotent,`Concise.ConstructiveScope.remove_commute,`Concise.ConstructiveScope.termRegisters_substitute,`Concise.ConstructiveScope.formulaRegisters_substitute,`Concise.ConstructiveScope.substituteA_of_not_mem,`Concise.ConstructiveScope.supported_substitute,`Concise.ConstructiveScope.formulaNodes,`Concise.ConstructiveScope.formulaNodes_substitute,`Concise.ConstructiveScope.closedValue_of_registers_nil,`Concise.ConstructiveScope.infer_closed_of_values,`Concise.ConstructiveScope.children_from_derivations,`Concise.ConstructiveScope.derivation,`Concise.ConstructiveScope.complete]
  let mut rows : Array Json := #[]
  for n in names do
    let some info := env.find? n | throwError "Missing public declaration {n}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),
      ("type",toJson (reprStr (normType info.type))),
      ("universes",toJson (info.levelParams.map Name.toString))]
  liftIO <| IO.FS.writeFile "/private/tmp/CH2ConstructiveCompletenessScope/public-before-types.json" (Json.pretty (toJson rows))
  logInfo m!"Exported {rows.size} public type/universe rows"
