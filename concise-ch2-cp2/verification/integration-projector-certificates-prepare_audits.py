from pathlib import Path
import json,re
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCertificateIntegration');old=Path('/private/tmp/CH2ProjectorCertificate')
repl={f'ProjectorCertificate{k}Draft':f'ProjectorCertificate{k}' for k in ['Core','Semantics','Solution']}
def canon(s):
 for a,b in repl.items():s=s.replace(a,b)
 return s
core=canon((old/'CoreAudit.lean').read_text()).replace(str(old),str(t))
(t/'CoreAudit.lean').write_text(core)
audit=canon((old/'Audit.lean').read_text()).replace(str(old),str(t))
audit=audit.replace('import Concise.ProjectorCertificateSolution\n','import Concise.ProjectorCertificateSolution\nimport Concise.TraceProjectors\n')
audit=audit.replace('`Concise.ProjectorCertificateSemantics,`Concise.ProjectorCertificateSolution]', '`Concise.ProjectorCertificateSemantics,`Concise.ProjectorCertificateSolution,\n    `Concise.TraceProjectorData,`Concise.TraceProjectors]')
configs=json.loads(canon((old/'integration-route-config.json').read_text()))
old_ids=['Concise.GenericTraceProjectors.rankOne_mul','Matrix.vecMulVec_mul_vecMulVec','Matrix.vecMulVec_mul','Matrix.mul_vecMulVec','Concise.GenericTraceProjectors.projector_idempotent','sorryAx']
S='Concise.ProjectorCertificateSemantics.'; C='Concise.ProjectorCertificateCore.'
configs['Concise.TraceProjectors.rankOne_mul']={'required':[S+'rankOne_of_accepted',S+'factor_of_formula',S+'outer_product_from_factors',S+'code_accepted',C+'accepted'],'forbidden':old_ids}
configs['Concise.TraceProjectors.projector_idempotent']={'required':[S+'projector_idempotent_of_accepted',S+'factor_of_formula',S+'outer_product_from_factors',S+'code_accepted',C+'accepted'],'forbidden':old_ids}
arr=lambda xs:'#['+', '.join('`'+x for x in xs)+']'
entries=',\n'.join('(`'+n+', '+arr(v['required'])+', '+arr(v['forbidden'])+')' for n,v in configs.items())
start=audit.index('  let checks : Array (Name × Array Name × Array Name) := #[')
end=audit.index('\n  let mut rows : Array Json := #[]',start)
audit=audit[:start]+'  let checks : Array (Name × Array Name × Array Name) := #['+entries+']'+audit[end:]
(t/'Audit.lean').write_text(audit)
(t/'integration-route-config.json').write_text(json.dumps(configs,indent=2))
(t/'route-config.json').write_text(json.dumps([{'root':n,**v} for n,v in configs.items()],indent=2))
# Recompile exact frozen drafts privately, so no stale imported module ownership is used.
for name in [*repl,'TraceProjectorDraft']:
 (t/'Concise'/f'{name}.lean').write_bytes((r/'staging'/f'{name}.lean').read_bytes())
# One raw compiled-signature check for every new source-named declaration and every old TP one.
pairs=[]
for name in repl:
 for n in re.findall(r'^(?:def|abbrev|theorem)\s+(\w+)',(r/'staging'/f'{name}.lean').read_text(),re.M):
  pairs.append((f'Concise.{name}.{n}',f'Concise.{repl[name]}.{n}'))
for n in re.findall(r'^(?:def|abbrev|theorem)\s+(\w+)',(t/'TraceProjectors.before.lean').read_text(),re.M):
 pairs.append((f'Concise.TraceProjectorDraft.{n}',f'Concise.TraceProjectors.{n}'))
header='''import Lean
import Concise.ProjectorCertificateSolution
import Concise.TraceProjectors
import Concise.ProjectorCertificateSolutionDraft
import Concise.TraceProjectorDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorCertificateSignatures

def renameName (n : Name) : Name :=
  let n := n.replacePrefix `Concise.ProjectorCertificateCoreDraft `Concise.ProjectorCertificateCore
  let n := n.replacePrefix `Concise.ProjectorCertificateSemanticsDraft `Concise.ProjectorCertificateSemantics
  let n := n.replacePrefix `Concise.ProjectorCertificateSolutionDraft `Concise.ProjectorCertificateSolution
  n.replacePrefix `Concise.TraceProjectorDraft `Concise.TraceProjectors

def renameType (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renameName n) us)
    | _ => none) e

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[PAIRS]
  let moved := #[`Concise.TraceProjectors.Operator, `Concise.TraceProjectors.dualRow,
    `Concise.TraceProjectors.rankOne, `Concise.TraceProjectors.projector,
    `Concise.TraceProjectors.dualRow_dot]
  let mut rows : Array Json := #[]
  for (oldName, newName) in pairs do
    let some oldInfo := env.checked.get.find? oldName | throwError "Missing old {oldName}"
    let some newInfo := env.checked.get.find? newName | throwError "Missing new {newName}"
    unless oldInfo.levelParams == newInfo.levelParams do
      throwError "Changed universe parameters {oldName} -> {newName}"
    unless renameType oldInfo.type == newInfo.type do
      throwError "Changed raw signature {oldName} -> {newName}"
    let some idx := env.getModuleIdxFor? newName | throwError "Missing module owner {newName}"
    let owner := env.header.moduleNames[idx]!
    if moved.contains newName then
      unless owner == `Concise.TraceProjectorData do throwError "Wrong relocated owner {newName}: {owner}"
    else if (`Concise.TraceProjectors).isPrefixOf newName then
      unless owner == `Concise.TraceProjectors do throwError "Wrong retained owner {newName}: {owner}"
    rows := rows.push (Json.mkObj [("old",toJson oldName.toString),
      ("canonical",toJson newName.toString), ("owner",toJson owner.toString),
      ("raw_type_equal_after_namespace_rename",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificateIntegration/signature-comparison.json" (Json.arr rows).pretty
  logInfo m!"Compared {rows.size} raw compiled signatures and checked relocated ownership"
end ProjectorCertificateSignatures
'''
header=header.replace('PAIRS',',\n'.join('(`'+a+', `'+b+')' for a,b in pairs))
header=header.replace('open Lean Elab Command','open Lean Elab Command Meta')
header=header.replace('    unless renameType oldInfo.type == newInfo.type do\n      throwError "Changed raw signature {oldName} -> {newName}"', '    let expected := renameType oldInfo.type\n    let rawEqual := expected == newInfo.type\n    unless rawEqual do\n      unless (← liftTermElabM (withTransparency .all (isDefEq expected newInfo.type))) do\n        throwError "Changed signature {oldName} -> {newName}"\n      logInfo m!"Definitionally equal instance expression: {oldName} -> {newName}"\n      logInfo m!"Old expression: {repr expected}"\n      logInfo m!"New expression: {repr newInfo.type}"')
header=header.replace('("raw_type_equal_after_namespace_rename",toJson true)', '("raw_type_equal_after_namespace_rename",toJson rawEqual),\n      ("definitionally_equal_after_namespace_rename",toJson true)')
header=header.replace('Compared {rows.size} raw compiled signatures', 'Compared {rows.size} compiled signatures')
(t/'SignatureAudit.lean').write_text(header)
print('Routes',len(configs),'signature comparisons',len(pairs))
