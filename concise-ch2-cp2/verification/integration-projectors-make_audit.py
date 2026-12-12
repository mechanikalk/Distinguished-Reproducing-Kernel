from pathlib import Path
import json
p=Path('/private/tmp/CH2ProjectorIntegration')
m=json.loads((p/'preservation-map.json').read_text());repl=m['replacement_map']
def transform(s):
 for a,b in repl.items():s=s.replace(a,b)
 return s
configs=[]
for path in [Path('/private/tmp/CH2TraceProjectors/route-config.json'),Path('/private/tmp/CH2TraceProjectors/generic-route-config.json'),Path('/private/tmp/CH2ClosedProjectorCycles/route-config.json')]:
 configs.extend(json.loads(transform(path.read_text())))
(p/'route-config.json').write_text(json.dumps(configs,indent=2))
(p/'integration-route-config.json').write_text(json.dumps({x['root']:{'required':x['required'],'forbidden':x['forbidden']} for x in configs},indent=2))
old=Path('/private/tmp/CH2TraceProjectors/Audit.lean').read_text();helper=old[old.index('def direct'):old.index('run_cmd do')]
def arr(xs):return '#['+', '.join('`'+n for n in xs)+']'
entries=['(`'+r['root']+', '+arr(r['required'])+', '+arr(r['forbidden'])+')' for r in configs]
body='''import Lean
import Concise.ClosedProjectorCycles
import Concise.ClosedProjectorCyclesDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorIntegrationAudit
'''+helper+'''
def renameName (n : Name) : Name :=
  let n := n.replacePrefix `Concise.GenericTraceProjectorDraft `Concise.GenericTraceProjectors
  let n := n.replacePrefix `Concise.TraceProjectorDraft `Concise.TraceProjectors
  n.replacePrefix `Concise.ClosedProjectorCyclesDraft `Concise.ClosedProjectorCycles

def renameType (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renameName n) us)
    | _ => none) e

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[PAIRS]
  let mut rows : Array Json := #[]
  for (oldName, newName) in pairs do
    let some oldInfo := env.checked.get.find? oldName | throwError "Missing old {oldName}"
    let some newInfo := env.checked.get.find? newName | throwError "Missing new {newName}"
    unless oldInfo.levelParams == newInfo.levelParams do
      throwError "Changed universe parameters {oldName} -> {newName}"
    unless renameType oldInfo.type == newInfo.type do
      throwError "Changed raw signature {oldName} -> {newName}"
    rows := rows.push (Json.mkObj [("old",toJson oldName.toString),
      ("canonical",toJson newName.toString), ("raw_type_equal_after_namespace_rename",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorIntegration/signature-comparison.json" (Json.arr rows).pretty
  logInfo m!"Compared {rows.size} raw compiled signatures"
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[ENTRIES]
  let mut rows : Array Json := #[]
  for (root, required, forbidden) in checks do
    unless (env.checked.get.find? root).isSome do throwError "Missing root {root}"
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("closure_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorIntegration/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.TraceProjectors,`Concise.GenericTraceProjectors,`Concise.ClosedProjectorCycles]
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorIntegration/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end ProjectorIntegrationAudit
'''
body=body.replace('ENTRIES',',\n'.join(entries)).replace('PAIRS',',\n'.join('(`'+r['old']+', `'+r['new']+')' for r in m['source_named_declarations']))
body+='\n'.join('#check '+r['new'] for r in m['source_named_declarations'])+'\n'
(p/'Audit.lean').write_text(body)
print('prepared',len(configs),'routes;',len(m['source_named_declarations']),'compiled type comparisons')
# Provide original frozen .oleans only in isolated prefix for exact compiled comparison.
for name,src in [('TraceProjectorDraft',Path('/private/tmp/CH2TraceProjectors/Concise')),('GenericTraceProjectorDraft',Path('/private/tmp/CH2TraceProjectors/Concise')),('ClosedProjectorCyclesDraft',Path('/private/tmp/CH2ClosedProjectorCycles/Concise'))]:
 for f in src.glob(name+'.*'):
  q=p/'Concise'/f.name
  if not q.exists():q.symlink_to(f)
