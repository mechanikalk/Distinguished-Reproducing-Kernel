from pathlib import Path
p=Path('/private/tmp/CH2ProjectorCovariance')
template='''import Lean
import MODULE
set_option maxHeartbeats 0
open Lean Elab Command
namespace CovarianceProofSnapshot

def renamed (n : Name) : Name :=
  let n := n.replacePrefix `Concise.ProjectorCovarianceDraft `Concise.ProjectorCovariance
  n.replacePrefix `_private.Concise.ProjectorCovarianceDraft `_private.Concise.ProjectorCovariance

def renameExpr (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renamed n) us)
    | _ => none) e

def body (i : ConstantInfo) : Option Expr :=
  match i with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `MODULE do continue
    rows := rows.push (Json.mkObj [("name",toJson (renamed name).toString),
      ("original_name",toJson name.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("level_parameters",toJson (reprStr info.levelParams)),
      ("raw_type",toJson (reprStr (renameExpr info.type))),
      ("raw_body",toJson ((body info).map fun e => reprStr (renameExpr e)))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCovariance/OUTPUT.json" (Json.arr rows).pretty
  logInfo m!"Exported complete raw types/bodies for {rows.size} owned declarations"
end CovarianceProofSnapshot
'''
for name,module,out in [('DraftSnapshot','Concise.ProjectorCovarianceDraft','draft-proof-snapshot'),('CanonicalSnapshot','Concise.ProjectorCovariance','canonical-proof-snapshot')]:
 (p/f'{name}.lean').write_text(template.replace('MODULE',module).replace('OUTPUT',out))
