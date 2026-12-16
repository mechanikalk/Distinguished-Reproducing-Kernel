from pathlib import Path
import json
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1]
paths=['ideal/owned-axioms.json','unique/core-audit/owned-axioms.json','unique/audit/owned-axioms.json','codecs/owned-axioms.json','root-module-audit/owned-axioms.json']
rows=[]
for p in paths:
 rs=json.loads((N/p).read_text())['rows']
 if p.startswith('unique/core'):rs=[r for r in rs if r['module']=='NativeUniquePairCore']
 rows+=rs
mods=json.loads((N/'canonical-source-cohort.json').read_text())['new_modules']
def rename(n):
 for m in mods:
  stem=m.removeprefix('Concise.');prefix='_private.'+stem+'.'
  if n.startswith(prefix):return '_private.'+m+'.'+n[len(prefix):]
 return n
for r in rows:r['name']=rename(r['name']);r['module']='Concise.'+r['module']
assert len(rows)==327 and len({r['name'] for r in rows})==327
(D/'expected-prototype-variants.json').write_text(json.dumps(rows,indent=2)+'\n')
prior=R/'verification/work-native-geometry/canonical-audit'
s=(prior/'Audit.lean').read_text();head=s[:s.index('def modules :')];body=s[s.index('run_cmd do'):]
expected='def expected : Array (String × String × String) := #[\n'+',\n'.join('  ('+','.join(json.dumps(r[k]) for k in ['name','module','kind'])+')' for r in rows)+'\n]\n'
head+='def modules : Array Name := #['+','.join('`'+m for m in mods)+']\n'+expected+'\nend CanonicalNativeAudit\n\nopen Lean Elab Command CanonicalNativeAudit in\n'
body=body.replace(str(prior),str(D)).replace('names.size == 853','names.size == 327').replace('allOwned.size == 5192 && localRows.size == 11835','allOwned.size == 5519 && localRows.size == 12162').replace('conciseModules.size == 130','conciseModules.size == 140')
body=body.replace('  let graph := buildGraph env names','''  let oldFrame := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `Drk.Papers.NoFreeParameters.CarriedAnchorFrame && (direct env n).kind == "theorem" then some n else none).toArray.qsort Name.lt
  unless oldFrame.size == 16 do throwError "Old-frame census changed: {oldFrame.size}"
  IO.FS.writeFile (directory / "old-frame-theorems.json") (Json.pretty <| toJson (oldFrame.map Name.toString))
  let graph := buildGraph env (names ++ oldFrame)''')
body=body.replace('("kind", toJson node.kind), ("dependencies"','("kind", toJson node.kind), ("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)), ("dependencies"')
body=body.replace('    rows := rows.push <| Json.mkObj', '''    if #[`Concise.NativeIdealCore, `Concise.NativeUniquePairCore, `Concise.NativeUniquePairCodecs, `Concise.NativeCompanionCore].contains env.header.moduleNames[idx]! then
      unless builtin.isEmpty do throwError "New core axiom leak {n}: {builtin}"
    rows := rows.push <| Json.mkObj''')
body=body.replace('Fresh builtin/memo equality for all853 unique owners of eleven native modules. The full130 census and local graph are fresh; old4339 builtin queries are not repeated here. Fifteen shared generated equations appeared in two prototype audit branches and are counted once here.','Fresh builtin/memo equality for all327 unique owners of ten native defining-clause modules. The full140 census and local graph are fresh; old5192 builtin queries are not repeated here.').replace('Fresh130-module','Fresh140-module')
(D/'Audit.lean').write_text(head+body)
runner=(prior/'run_audit.py').read_text().replace('==118','==129').replace('== 118','== 129').replace('Actual canonical130 census and all853 unique new-owned builtin/memo audits; all canonical sources/artifacts and main119 sources pinned before/after.','Actual canonical140 census and all327 unique new-owned builtin/memo audits; all canonical sources/artifacts and main130 sources pinned before/after.').replace('main119_sources_unchanged','main130_sources_unchanged')
(D/'run_audit.py').write_text(runner)
print('prepared actual327 canonical audit')
