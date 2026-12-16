"""Independent replay of final15 audit evidence, without Lean execution."""
from pathlib import Path
from collections import defaultdict,deque,Counter
import hashlib,json,re,ast
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';A=Y/'audit';D=Path(__file__).resolve().parent;O=A/'attempt-2-generated-injectivity-axiom';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());rel=lambda p:str(p.relative_to(R))
cp=Y/'prototype-source-cohort-v2.json';assert sha(cp)=='af2f453b943e7480c15a729ff08ecf5dff79f99a309c1b2b29c502614524c64b';cohort=read(cp);prev=read(Y/'prototype-source-cohort.json');assert len(cohort['modules'])==cohort['module_count']==15
oldmods={r['module']:r for r in prev['modules']};changed=[]
for r in cohort['modules']:
 assert sha(R/r['source'])==r['source_sha256'] and sha(R/r['artifact'])==r['artifact_sha256']
 if r['source_sha256']!=oldmods[r['module']]['source_sha256']:changed.append(r['module'])
assert changed==['NativeEqualityProblemCore'];before=(O/'prototype/NativeEqualityProblemCore.lean').read_text();after=(Y/'NativeEqualityProblemCore.lean').read_text();restored=after.replace('set_option genInjectivity false\n','').replace('set_option backward.match.sparseCases false\n','');assert restored==before
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in run['command'];assert run['inputs_sha256']==sha(A/'inputs.json')
pins=read(A/'inputs.json');assert pins['cohort_sha256']==sha(cp)
for p,h in pins['files'].items():assert sha(R/p)==h,p
for n in ['compiled-inventory.json','full-graph.json','owned-axioms.json','historical-supplier-inventory.json','imported-modules.json']:assert run[n+'_sha256']==sha(A/n)
# The revised actual search path resolves upstream Concise imports from the frozen complete140 package.
C=R/'verification/native-datum-clauses-canonical-checkpoint/candidate';paths=(A/'LEAN_PATH').read_text().strip().split(':');assert paths[:5]==list(map(str,[A,Y/'frame',Y/'codecs',Y,C]))
assert all(not Path(p).is_relative_to(R/'verification') for p in paths[5:])
for p in C.rglob('*'):
 if p.is_file():assert pins['files'][rel(p)]==sha(p)
for r in cohort['modules']:
 module=r['module'];matches=[Path(p)/(module.replace('.','/')+'.olean') for p in paths];actual=next(p for p in matches if p.is_file());assert actual.resolve()==(R/r['artifact']).resolve()
source=(A/'Audit.lean').read_text();ast.parse((A/'run_audit.py').read_text());mods={r['module'] for r in cohort['modules']};assert set(re.findall(r'^import (Native\w+)$',source,re.M))==mods
core=set(cohort['core_modules']);assert len(core)==6 and set(re.findall(r'`(Native\w+)',next(s for s in source.splitlines() if 'let coreModules :' in s)))==core
raw=read(A/'full-graph.json');rows={r['name']:r for r in raw};inventory=read(A/'compiled-inventory.json');owners={r['name']:r for r in inventory};ax=read(A/'owned-axioms.json');assert len(rows)==len(raw)==21548 and len(owners)==len(inventory)==ax['owned_count']==len(ax['rows'])==409
assert {r['module'] for r in inventory}==mods and {n for n,r in rows.items() if r['module'] in mods}==set(owners)
reverse=defaultdict(set)
for n,r in rows.items():
 assert r['kind']!='missing' and set(r['dependencies'])<=rows.keys()
 if r['kind']=='quotient':assert not r['dependencies'] and not r['body_references']
 else:assert set(r['type_references'])|set(r['body_references'])<=set(r['dependencies'])
 for child in r['dependencies']:reverse[child].add(n)
axioms={n for n,r in rows.items() if r['kind']=='axiom'};assert axioms=={'Classical.choice','Quot.sound','propext'}==set(ax['axiom_union'])
recomputed=defaultdict(set)
for axiom in axioms:
 todo=[axiom];seen=set()
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);recomputed[n].add(axiom);todo+=list(reverse[n])
for row in ax['rows']:
 n=row['name'];assert row['equal'] and set(row['builtin_axioms'])==set(row['memoized_axioms'])==recomputed[n]
 assert row['module']==owners[n]['module']==rows[n]['module'] and row['kind']==owners[n]['kind']==rows[n]['kind']
 if row['module'] in core:assert row['builtin_axioms']==[]
seen=set();todo=list(owners)
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);todo+=rows[n]['dependencies']
assert seen==set(rows)
old={r['name']:r for r in read(O/'full-graph.json')};retired={'Concise.NativeEqualityProblemCore.Problem.mk.inj','Concise.NativeEqualityProblemCore.Problem.mk.injEq'};assert old.keys()-rows.keys()==retired and not rows.keys()-old.keys()
assert not any(set(r['dependencies'])&retired for n,r in old.items() if n not in retired)
for n,r in rows.items():assert all((sorted(old[n][k])==sorted(v) if isinstance(v,list) else old[n][k]==v) for k,v in r.items()),n
historical=read(A/'historical-supplier-inventory.json');assert len(historical)==len({r['name'] for r in historical})==233 and all(r['kind']=='theorem' for r in historical)
oldmodnames=set(re.findall(r'`(Drk\.[A-Za-z0-9_.]+)',source[source.index('let historicalModules'):source.index('let mut owned')]))
imported=set(read(A/'imported-modules.json')); absent={'Drk.Papers.NoFreeParameters.ActualGeneratedCarrier','Drk.Papers.NoFreeParameters.CompactCubicSections'}
assert len(oldmodnames)==10 and oldmodnames-imported==absent and {r['module'] for r in historical}==oldmodnames-absent
files=[A/'Audit.lean',A/'run_audit.py',A/'inputs.json',A/'LEAN_PATH',A/'Audit-result.json',A/'compiled-inventory.json',A/'full-graph.json',A/'owned-axioms.json',A/'historical-supplier-inventory.json',A/'imported-modules.json',cp,Y/'prototype-source-cohort.json',O/'manifest.json',O/'Audit-result.json',D/'membership-route-contract.json',Path(__file__)]
coreowners=[r for r in ax['rows'] if r['module'] in core]
out={'status':'passed-independent-full-auditor-review','unresolved':[],'reviewed_files':{rel(p):sha(p) for p in files},'strict_actual_run_exit_code':0,'fresh_builtin_memo_owned_queries':409,'independent_python_graph_axiom_replay':True,'full_graph_nodes':21548,'full_graph_edges':sum(len(r['dependencies']) for r in rows.values()),'core_module_count':6,'core_owned_declarations':len(coreowners),'core_owned_theorems':sum(r['kind']=='theorem' for r in coreowners),'core_axiom_union':[],'axiom_union':sorted(axioms),'historical_supplier_count':233,'historical_modules_configured':10,'historical_modules_actually_imported':8,'configured_historical_modules_not_imported':sorted(absent),'removed_unused_generated_theorems':sorted(retired),'retired_have_no_outside_incoming_references':True,'all_surviving_full_graph_rows_exact':True,'correction_scope':'Only two ProblemCore compiler options were inserted. Two unused generated injectivity theorems were retired; every surviving full imported reference row is exact. Raw expression preservation is not claimed by this graph comparison.','collector_review':'checked environment TYPE/BODY constants, inductive constructors and builtin quotient-primitive terminal policy; missing vertices rejected. Exact module owner inventory includes private/generated declarations; per-owner built-in collectAxioms equals independent memoized graph reachability. Python independently replayed all409 AX sets.','input_binding_review':'The failed first import-path attempt is retained. Final actual LEAN_PATH binds all15 prototype source/artifacts and complete frozen140 upstream artifacts, eliminating mutable verification-candidate fallback. Current pins rehashed.','route_scope':'Independent28 membership contract already validated with exact approved scalar/basis contexts. Calibration combined full15 route/postprocessor policy requires separate review before final package freeze.','duplicate_lean_execution':False,'main_files_written':False,'original_files_written':False}
p=D/'full-auditor-independent-review.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p));print('core',len(coreowners),sum(r['kind']=='theorem' for r in coreowners))
