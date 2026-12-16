import Lean
import ScopeLegacyBridge
import Concise.ConstructiveScopeBridge
set_option maxHeartbeats 0
open Lean Elab Command
namespace ScopeIntegrationExport

def normName (n : Name) : Name :=
  (((n.toString.replace "Concise.ConstructiveScopeDraft" "Concise.ConstructiveScope").replace "ScopeLegacyBridge" "Concise.ConstructiveScopeBridge").replace "ScopeCore" "Concise.ConstructiveScope").toName

def levelJson : Level → Json
  | .zero => toJson (["zero"] : List String)
  | .succ a => Json.arr #[toJson "succ", levelJson a]
  | .max a b => Json.arr #[toJson "max", levelJson a, levelJson b]
  | .imax a b => Json.arr #[toJson "imax", levelJson a, levelJson b]
  | .param n => Json.arr #[toJson "param", toJson n.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]

partial def exprJson : Expr → Json
  | .bvar n => Json.arr #[toJson "bvar", toJson n]
  | .fvar n => Json.arr #[toJson "fvar", toJson n.name.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]
  | .sort u => Json.arr #[toJson "sort", levelJson u]
  | .const n us => Json.arr #[toJson "const", toJson (normName n).toString, toJson (us.map levelJson)]
  | .app f a => Json.arr #[toJson "app", exprJson f, exprJson a]
  | .lam _ t b bi => Json.arr #[toJson "lam", toJson (reprStr bi), exprJson t, exprJson b]
  | .forallE _ t b bi => Json.arr #[toJson "forall", toJson (reprStr bi), exprJson t, exprJson b]
  | .letE _ t v b nd => Json.arr #[toJson "let", toJson nd, exprJson t, exprJson v, exprJson b]
  | .lit (.natVal n) => Json.arr #[toJson "nat", toJson n]
  | .lit (.strVal s) => Json.arr #[toJson "string", toJson s]
  | .mdata _ b => exprJson b
  | .proj n i b => Json.arr #[toJson "proj", toJson (normName n).toString, toJson i, exprJson b]

def value? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless #[`ScopeCore, `ScopeLegacyBridge, `Concise.ConstructiveScope, `Concise.ConstructiveScopeBridge].contains owner do continue
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("normalized_name",toJson (normName name).toString),("owner",toJson owner.toString),
      ("type",exprJson info.type),("universes",toJson (info.levelParams.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "other")),
      ("value",((value? info).map exprJson).getD Json.null),
      ("raw_type",toJson (reprStr info.type)),
      ("raw_value",toJson (((value? info).map reprStr).getD ""))])
  unless rows.size == 206 do throwError "Unexpected two-module ownership {rows.size}"
  IO.FS.writeFile "/private/tmp/CH2ScopeIntegration/compiled-declarations.json" (Json.arr rows).compress
  logInfo m!"Exported {rows.size} complete declarations from both modules"
end ScopeIntegrationExport
