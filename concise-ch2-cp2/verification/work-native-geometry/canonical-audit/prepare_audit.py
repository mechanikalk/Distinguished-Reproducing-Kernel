from pathlib import Path
import json
R=Path(__file__).resolve().parents[3];Q=R/'verification/work-native-geometry';D=Path(__file__).resolve().parent
rows=[]
for p in [Q/'core/owned-axioms.json',Q/'codecs/owned-axioms.json',Q/'semantics/audit/owned-axioms.json',Q/'membership-audit/owned-axioms.json']:rows+=json.loads(p.read_text())['rows']
co=json.loads((Q/'canonical-source-cohort.json').read_text());mods=co['new_modules']
def ren(n):
 for m in mods:
  s=m.removeprefix('Concise.');p='_private.'+s+'.'
  if n.startswith(p):return '_private.'+m+'.'+n[len(p):]
 return n
for r in rows:r['name']=ren(r['name']);r['module']='Concise.'+r['module'] if not r['module'].startswith('Concise.') else r['module']
assert len(rows)==868 and len({r['name'] for r in rows})==853
(D/'expected-prototype-variants.json').write_text(json.dumps(rows,indent=2)+'\n')
old=(R/'verification/work-kernel-pairing/canonical-audit-header-corrected/Audit.lean').read_text();head=old[:old.index('def modules :')]
expected='def expected : Array (String × String × String) := #[\n'+',\n'.join('  ('+','.join(json.dumps(r[k]) for k in ['name','module','kind'])+')' for r in rows)+'\n]\n'
head=head.replace('namespace CanonicalPairingAudit','namespace CanonicalNativeAudit')
head+='def modules : Array Name := #['+','.join('`'+m for m in mods)+']\n'+expected+'\nend CanonicalNativeAudit\n\nopen Lean Elab Command CanonicalNativeAudit in\n'
body=old[old.index('run_cmd do'):].replace(str(R/'verification/work-kernel-pairing/canonical-audit-header-corrected'),str(D))
body=body.replace('modules.contains moduleName || changes.contains n','modules.contains moduleName')
a=body.index('  unless names.size == 91');b=body.index('  let conciseModules :=',a)
body=body[:a]+'''  unless names.size == 853 && names.all (fun n => expected.any (fun row => row.1 == n.toString)) && expected.all (fun row => names.any (fun n => n.toString == row.1)) do
    throwError "Native declaration inventory differs: {names.size}"
  for n in names do
    let some idx := env.getModuleIdxFor? n | throwError "Missing expected owner {n}"
    unless expected.any (fun (name, m, k) => name == n.toString && env.header.moduleNames[idx]!.toString == m && (direct env n).kind == k) do
      throwError "Unexpected owner or kind {n}"
  unless allOwned.size == 5192 && localRows.size == 11835 do
    throwError "Global census differs: {allOwned.size}/{localRows.size}"
'''+body[b:]
body=body.replace('conciseModules.size == 119','conciseModules.size == 130').replace('Fresh119-module','Fresh130-module')
body=body.replace('Fresh builtin/memo equality for all69 owners of six new math modules, all16 owners of the split incidence bridge, and six changed public arithmetic/carried roots. The global4339 declaration census and full local graph are fresh, but no all4339 builtin AX audit is claimed here.','Fresh builtin/memo equality for all853 unique owners of eleven native modules. The full130 census and local graph are fresh; old4339 builtin queries are not repeated here. Fifteen shared generated equations appeared in two prototype audit branches and are counted once here.')
(D/'Audit.lean').write_text(head+body)
runner=(Q/'membership-audit/run_audit.py').read_text();start=runner.index('paths=');end=runner.index('pins=')
runner=runner[:start]+'''paths=[D/'Audit.lean',D/'run_audit.py',D/'prepare_audit.py',D/'expected-prototype-variants.json',Q/'CANONICAL_LEAN_PATH',Q/'canonical-source-cohort.json',Q/'canonical-build/result.json']
C=Q/'canonical-candidate'
paths += sorted(p for p in C.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
'''+runner[end:]
runner=runner.replace("Q/'LEAN_PATH'","Q/'CANONICAL_LEAN_PATH'").replace('Private root membership5 actual owners, all frozen native dependencies and canonical119 artifacts; main119 source pins before/after.','Actual canonical130 census and all853 unique new-owned builtin/memo audits; all canonical sources/artifacts and main119 sources pinned before/after.')
(D/'run_audit.py').write_text(runner)
