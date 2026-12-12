from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];C=Y/'codecs'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
source_review=read(D/'native-equality-codecs-source-review.json')
assert sha(C/'NativeEqualityCodecs.lean')=='999d2e34cf1e2ec003fd2740a63a88c60a487e114d9de551969eb06b37300606'
assert sha(C/'NativeEqualityCodecs.olean')=='5302d4e1cc698743e8ba0ee932cc56149019f7e36e83f200da8b7f6c1aa91dee'
for result,inputs in [('Audit-result.json','audit-inputs.json'),('checks-result.json','checks-inputs.json'),('build-3/result.json','build-3/inputs.json')]:
 r=read(C/result);assert r['exit_code']==0 and r['bound_source_artifact_files_unchanged'] and '-DwarningAsError=true' in r['command']
 assert r['inputs_sha256']==sha(C/inputs)
 pins=read(C/inputs)
 for rel,h in pins.get('files',pins).items():assert sha(R/rel)==h,rel
ax=read(C/'owned-axioms.json');inventory=read(C/'compiled-inventory.json');graph={r['name']:r for r in read(C/'full-graph.json')};route=read(C/'routes.json')
assert ax['status']=='passed' and ax['owned_count']==len(ax['rows'])==len(set(inventory))==44
assert {r['name'] for r in ax['rows']}==set(inventory) and len(graph)==764
assert all(r['builtin_axioms']==r['memoized_axioms']==[] and r['equal'] and r['module']=='NativeEqualityCodecs' for r in ax['rows'])
assert all(set(r['dependencies'])<=graph.keys() and r['kind']!='missing' for r in graph.values())
def closure(root):
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo+=graph[n]['dependencies']
 return seen
assert route['status']=='passed' and len(route['all_owned_direction_checks'])==44 and len(route['routes'])==11
for r in ax['rows']:
 reached=closure(r['name']);assert not {'sorryAx','propext','Classical.choice','Quot.sound'}&reached
 assert not [n for n in reached if any(n.startswith(p) or graph[n]['module'].startswith(p) for p in route['forbidden_prefixes'])]
for r in route['routes']:
 reached=closure(r['root']);assert set(r['required'])<=reached and set(r['direct_body'])<=set(graph[r['root']]['body_references'])
 assert r['closure_count']==len(reached)
checks=read(C/'checks-result.json');names=re.findall(r'^theorem (\w+)',(C/'RuntimeChecks.lean').read_text(),re.M)
assert names==checks['kernel_checked_probe_theorems'] and len(names)==16 and checks['all_proof_constructors_exercised']==10
# Same reviewed builtin collection policy as prior audited native core: direct types/bodies,
# inductive constructor edges and reverse reachability memo; every actual-owned constant queried.
head=(C/'Audit.lean').read_text();old=(R/'verification/work-native-datum-clauses/ideal/Audit.lean').read_text()
for name,nextname in [('direct','structure Graph'),('buildGraph','def collectAll'),('collectAll','def sorted')]:
 def part(s):return s[s.index('def '+name):s.index(nextname,s.index('def '+name))].strip()
 assert part(head)==part(old),name
paths=[C/n for n in ['NativeEqualityCodecs.lean','NativeEqualityCodecs.olean','Audit.lean','run_audit.py','Audit-result.json','audit-inputs.json','owned-axioms.json','compiled-inventory.json','full-graph.json','replay_routes.py','routes.json','RuntimeChecks.lean','RuntimeChecks.log','checks-result.json','checks-inputs.json','run_checks.py','build-3/result.json','audit-attempt-1/Audit-result.json']]
paths += [Y/'NativeEqualityCore.lean',Y/'NativeEqualityCore.olean',D/'native-equality-codecs-source-review.json',Path(__file__)]
out={'status':'passed','unresolved':[],'review_kind':'independent audit-policy, strict-run lineage and graph/runtime evidence supplement',
 'reviewed_files':{str(p.relative_to(R)):sha(p) for p in paths},'actual_owned_declarations':44,'builtin_memo_empty_axioms_for_every_owner':True,
 'full_imported_graph_nodes':764,'independently_replayed_owned_exclusions':44,'independently_replayed_selected_routes':11,
 'kernel_checked_execution_probes':16,'proof_constructors_exercised':10,'lean_rerun_by_reviewer':False,
 'boundary':'The earlier inherited sparse-list lookup AX failure remains preserved. Root replaced that generic lookup and rebuilt dependencies; this supplement binds the corrected artifacts. The codec source and artifact remain exactly unchanged. AX[] is asserted only for these44 actual module-owned declarations and their measured closure, not for semantic interpretations, the whole datum, or foundations.'}
p=D/'native-equality-codecs-evidence-supplement.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
