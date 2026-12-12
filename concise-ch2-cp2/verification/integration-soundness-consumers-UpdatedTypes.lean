import Lean
import Concise

set_option maxHeartbeats 0
open Lean Elab Command
partial def stripMeta : Expr → Expr
  | .mdata _ body => stripMeta body
  | .app f a => .app (stripMeta f) (stripMeta a)
  | .lam n t b bi => .lam n (stripMeta t) (stripMeta b) bi
  | .forallE n t b bi => .forallE n (stripMeta t) (stripMeta b) bi
  | .letE n t v b nd => .letE n (stripMeta t) (stripMeta v) (stripMeta b) nd
  | .proj n i b => .proj n i (stripMeta b)
  | e => e
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`Concise.CompatibleCertificate, `Concise.CubicCertificate, `Concise.CubicSolution, `Concise.FieldIncidenceSolution, `Concise.IncidenceSolution, `Concise.PowerCertificateSemantics, `Concise.ProductSolution, `Concise.ProjectionSolution, `Concise.ProjectorCertificateSemantics, `Concise.SignedIncidenceSolution, `Concise.SolutionMembership]
  let mut rows : Array Json := #[]
  for (n,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx]!
    unless modules.contains moduleName do continue
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("module",toJson moduleName.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("universes",toJson (info.levelParams.map Name.toString)),("type",toJson (reprStr (stripMeta info.type)))])
  IO.FS.writeFile "/private/tmp/CH2SoundnessConsumersReview/updated-types.json" (Json.arr rows).pretty
  logInfo m!"Exported {rows.size} complete owned declaration types"
