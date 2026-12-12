from pathlib import Path
import json,hashlib,re
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCovariance');m=json.loads((t/'manifest.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert m['status']=='scratch_passed_and_frozen'
old=t/'Concise/ProjectorCovarianceDraft.lean';assert sha(old)==m['source_sha256']
new=r/'Concise/ProjectorCovariance.lean';assert not new.exists()
s=old.read_text().replace('Concise.ProjectorCovarianceDraft','Concise.ProjectorCovariance');new.write_text(s)
(t/'canonical-source-preservation.json').write_text(json.dumps({'old':str(old),'old_sha256':sha(old),'canonical':str(new),'canonical_sha256':sha(new),'only_replacement':['Concise.ProjectorCovarianceDraft','Concise.ProjectorCovariance'],'exact_byte_rewrite':s==old.read_text().replace('Concise.ProjectorCovarianceDraft','Concise.ProjectorCovariance')},indent=2)+'\n')
a=(t/'Audit.lean').read_text().replace('Concise.ProjectorCovarianceDraft','Concise.ProjectorCovariance').replace('/routes.json','/canonical-routes.json').replace('/owned-axioms.json','/canonical-owned-axioms.json')
a=a.replace('namespace ProjectorCovarianceAudit','namespace CanonicalCovarianceAudit').replace('end ProjectorCovarianceAudit','end CanonicalCovarianceAudit')
(t/'CanonicalAudit.lean').write_text(a)
config=(t/'route-config.json').read_text().replace('Concise.ProjectorCovarianceDraft','Concise.ProjectorCovariance');(t/'canonical-route-config.json').write_text(config)
preserve='''import Lean
import Concise.ProjectorCovariance
import Concise.ProjectorCovarianceDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace CovariancePreservation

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
  let mut targetCount := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.ProjectorCovariance then
      targetCount := targetCount + 1
  for (name, oldInfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `Concise.ProjectorCovarianceDraft do continue
    let canonical := renamed name
    let some newInfo := env.checked.get.find? canonical | throwError "Missing canonical {canonical}"
    let some newIdx := env.getModuleIdxFor? canonical | throwError "Missing owner {canonical}"
    unless env.header.moduleNames[newIdx]! == `Concise.ProjectorCovariance do
      throwError "Wrong canonical owner {canonical}"
    unless oldInfo.levelParams == newInfo.levelParams do throwError "Changed levels {name}"
    unless renameExpr oldInfo.type == newInfo.type do throwError "Changed raw type {name}"
    unless (body oldInfo).map renameExpr == body newInfo do throwError "Changed raw body {name}"
    rows := rows.push (Json.mkObj [("old",toJson name.toString),
      ("canonical",toJson canonical.toString),
      ("raw_type_equal_after_rename",toJson true),
      ("raw_body_equal_after_rename",toJson true),
      ("level_parameters_equal",toJson true)])
  unless rows.size == targetCount do throwError "Owned census differs: {rows.size} versus {targetCount}"
  IO.FS.writeFile "/private/tmp/CH2ProjectorCovariance/owned-preservation.json" (Json.arr rows).pretty
  logInfo m!"Preserved every type/body/universe parameter of {rows.size} owned declarations"
end CovariancePreservation
'''
(t/'PreservationAudit.lean').write_text(preserve)
print('Canonical source',sha(new))
