"""Independent read-only166 collector/comparator/direction review. No Lean rerun."""
from pathlib import Path
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration'
A=T/'canonical-audit';P=T/'canonical-preservation';M=T/'actual-main155-preservation';D=Path(__file__).parent
F=R/'verification/native-kernel-return-canonical-checkpoint';Z=R/'verification/work-native-finite-expansions/checkpoint';E=Z/'evidence/audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
verified={}
def verify(p,h):
 p=Path(p)
 if str(p) not in verified:verified[str(p)]=sha(p)
 assert verified[str(p)]==h,p
def run(folder,name,unchanged):
 r=read(folder/name);assert r['exit_code']==0 and r[unchanged] and '-DwarningAsError=true' in r['command']
 assert r['inputs_sha256']==sha(folder/'inputs.json')
 for p,h in read(folder/'inputs.json')['files'].items():verify(p,h)
 return r
audit=run(A,'Audit-result.json','bound_sources_artifacts_unchanged')
assert audit['main155_sources_unchanged'] and audit['all_actual_imported_modules_bound']
for f,h in audit['outputs'].items():verify(A/f,h)
co=read(T/'canonical-source-cohort.json');assert len(co['sources'])==166 and len(co['new_modules'])==11
for f,h in co['sources'].items():verify(T/'candidate'/f,h)
search=list(map(Path,(A/'LEAN_PATH').read_text().strip().split(':')))
resolved=read(A/'resolved-import-artifacts.json');actual_imports=set(read(A/'imported-modules.json'))
assert actual_imports<=resolved.keys()
for module in actual_imports:
 rel=Path(*module.split('.')).with_suffix('.olean')
 first=next((p/rel for p in search if (p/rel).is_file()),None)
 assert first is not None and str(first)==resolved[module]['path'];verify(first,resolved[module]['sha256'])
g={r['name']:r for r in read(A/'full-graph.json')};raw=read(A/'local-references-raw.json');local={r['name']:r for r in raw}
assert len(local)==len(raw)==12762 and all(set(r['dependencies'])<=g.keys() and r['kind']!='missing' for r in g.values())
ax=read(A/'owned-axioms.json');owners={r['name']:r for r in ax['rows']};assert len(owners)==193
assert read(A/'shared-owned-axioms.json')['rows']==read(A/'shared-prototype-inventory.json')==[]
assert {r['name'] for r in read(A/'compiled-inventory.json')}==set(owners)
assert {r['name'] for r in read(A/'expected-inventory.json')}==set(owners)
cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   k=todo.pop()
   if k in seen:continue
   seen.add(k);todo+=g[k]['dependencies']
  cache[n]=seen
 return cache[n]
for n,r in owners.items():
 c=closure(n);axes=sorted(x for x in c if g[x]['kind']=='axiom')
 assert axes==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and r['equal']
 assert (r['module'],r['kind'])==(g[n]['module'],g[n]['kind'])
 if r['module'] in ax['core_modules']:
  assert axes==[] and not any(g[x]['module'].startswith(('Drk.','Mathlib.')) for x in c)
assert sum(r['module'] in ax['core_modules'] for r in owners.values())==63
assert sum(r['module'] in ax['core_modules'] and r['kind']=='theorem' for r in owners.values())==19
old={r['name']:r for r in read(F/'local-references-raw.json')};assert len(old)==12569
for n,r in old.items():assert r==local[n]
assert set(local)-old.keys()==set(owners)
allowned=read(A/'all-owned-inventory.json');assert len(allowned)==6119 and sum(r['kind']=='theorem' for r in allowned)==4121
assert read(A/'census.json')=={'shared_prototype_declarations':0,'owned_theorems':4121,'owned_declarations':6119,'new_owned_declarations':193,'namespace_theorems':3772,'local_graph_rows':12762,'full_main_axiom_audit_claimed':False,'fresh_axiom_queries_planned':193,'concise_modules':166}
stems={s.removeprefix('Concise.') for s in co['new_modules']}
def rename(s):
 if s in stems:return 'Concise.'+s
 for m in stems:
  if s.startswith('_private.'+m+'.'):return '_private.Concise.'+s[len('_private.'):]
 return s
def mapped(x):
 if isinstance(x,str):return rename(x)
 if isinstance(x,list):return [mapped(y) for y in x]
 if isinstance(x,dict):return {rename(k):mapped(v) for k,v in x.items()}
 return x
prototype_ax={rename(r['name']):r for r in read(E/'owned-axioms.json')['rows']};assert set(prototype_ax)==set(owners)
for n,r in owners.items():assert sorted(r['builtin_axioms'])==sorted(prototype_ax[n]['builtin_axioms'])
gates=read(A/'all-owned-route-gates.json');specs=read(A/'full-route-specs.json')
assert gates==mapped(read(E/'all-owned-route-gates.json')) and specs==mapped(read(E/'route-specs.json'))
assert len(gates)==193 and len(specs)==60
fixed=set(read(A/'fixed-supplier-inventory.json'));hist={r['name'] for r in read(E/'monitored-historical-supplier-inventory.json')}
actualhist={r['name'] for r in read(A/'historical-supplier-inventory.json')}
assert len(hist)==323 and len(actualhist)==322 and hist-actualhist=={'Drk.DRK.ClosureProposal.mk.congr_simp'} and not actualhist-hist
contexts=0
for n,s in gates.items():
 c=closure(n);expected=set(s['diagnostic_expected_present']);ef=set(s['fixed_suppliers_expected_present'])
 assert c&hist==expected and c&fixed==ef and c&set(s['forbidden'])==expected|ef
 assert not any(x.startswith(p) for p in s['forbidden_prefixes'] for x in c)
 if s['fixed_certificate_independence']:assert not ef
 contexts+=bool(expected)
assert contexts==38
replay=read(A/'routes.json');rr={r['root']:r for r in replay['routes']};assert set(rr)==set(specs)
for n,s in specs.items():
 c=closure(n);assert set(s['required'])<=c and set(s['direct_body'])<=set(g[n]['body_references'])
 assert c&hist==set(s['diagnostic_expected_present']) and c&fixed==set(s['fixed_suppliers_expected_present'])
 assert rr[n]['full_dependency_count']==len(c) and set(rr[n]['fixed_suppliers_reached'])==c&fixed
 for target,steps in rr[n]['historical_paths'].items():
  cur=n
  for edge in steps:
   assert edge['from']==cur and edge['to'] in g[cur]['dependencies']
   dest=edge['to'];label='TYPE' if dest in g[cur]['type_references'] else 'BODY' if dest in g[cur]['body_references'] else 'CONSTRUCTOR';assert edge['edge']==label;cur=dest
  assert cur==target
assert (replay['ordinary_route_count'],replay['diagnostic_route_count'],replay['auxiliary_selected_routes'])==(27,33,7)
results={}
for folder,label,count,strict in [(P,'old-frozen155',5926,True),(P,'prototype',193,False),(M,'old-main',5926,True)]:
 result=run(folder,label+'-result.json','bound_inputs_unchanged');comparison=read(folder/(label+'-comparison.json'))
 assert result['comparison_sha256']==sha(folder/(label+'-comparison.json'))
 assert comparison['status']=='passed' and comparison['variant_rows']==len(comparison['rows'])==count
 names={r['name'] for r in comparison['rows']}
 if strict:assert names=={r['name'] for r in allowned if r['module'] not in co['new_modules']}
 else:assert names==set(owners)
 for row in comparison['rows']:
  assert all(row[k] for k in ['private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'])
  assert row['canonical_owner']==local[row['name']]['module']
  if strict:assert row['raw_type_equal'] and row['raw_body_equal'] and row['old_name']==row['name'] and row['old_owner']==row['canonical_owner']
 results[label]={'rows':count,'result_sha256':sha(folder/(label+'-result.json')),'comparison_sha256':sha(folder/(label+'-comparison.json')),'raw_body_equal':sum(r['raw_body_equal'] for r in comparison['rows'])}
snapshot=read(M/'snapshot.json')
for rel,r in snapshot['files'].items():verify(M/'frozen-main155'/rel,r['sha256']);verify(Path(r['source']),r['sha256'])
for rel,h in snapshot['source_hashes'].items():verify(R/rel,h)
assert snapshot['main_audit']['sha256']==sha(M/'main-audit.json')==sha(R/'verification/concise-audit.json')
actualold={r['name']:r for r in read(M/'main-local-references-raw.json')};assert len(actualold)==12569
for n,r in actualold.items():
 for k,v in local[n].items():assert r[k]==v
helpers=[T/'prepare_audit.py',T/'run_audit.py',T/'prepare_preservation.py',T/'run_preservation.py',T/'prepare_actual_main.py',T/'run_actual_main.py',A/'Audit.lean',A/'replay_contracts.py',P/'support.txt',P/'old-frozen155-Compare.lean',P/'prototype-Compare.lean',M/'old-main-Compare.lean']
evidence=[A/'Audit-result.json',A/'inputs.json',A/'census.json',A/'census-final.json',A/'full-graph.json',A/'local-references-raw.json',A/'owned-axioms.json',A/'shared-owned-axioms.json',A/'routes.json',A/'all-owned-route-gates.json',A/'full-route-specs.json',A/'historical-visibility-extension.json',M/'snapshot.json']
out={'status':'passed','unresolved':[],'scope':'Independent collector/raw-comparison helper review,193 builtin/memo graph replay, exact prototype60/193 policy preservation and separate frozen155 plus actual-main155 raw comparisons. No Lean rerun or main mutation.',
 'reviewed_helpers':{str(p):sha(p) for p in helpers},'reviewed_evidence':{str(p):sha(p) for p in evidence},'bound_files_rehashed':len(verified),
 'source_count':166,'all_owned_declarations':6119,'owned_theorems':4121,'namespace_theorems':3772,'new_owners':193,'shared_old_owners':0,'new_core_owners':63,'new_core_theorems':19,'core_axiom_union':[],
 'raw_comparisons':results,'old_local_rows_exact':12569,'selected_routes':60,'ordinary_routes':27,'contextual_routes':33,'external_assembly_routes':7,'all_owned_gates':193,'context_owners':38,
 'historical_monitored':323,'historical_imported':322,'retained_absent_historical':['Drk.DRK.ClosureProposal.mk.congr_simp'],
 'proof_body_exceptions':[],'old_axioms_all_fresh_claimed':False,'actual_main155_snapshot_sha256':sha(M/'snapshot.json'),'main155_metadata_completion_claimed_from_candidate':False,
 'scope_limits':['Whole Specification is assembled externally from arbitrary accepted companion/expansion clauses; this cohort has no single jointly checked native sentence.', 'Inherited scalar, basis, original admission/history and finite-presentation support remain explicit.','Raw old proof equality and imported-file binding are separate from fresh193 new-owner AX queries.'],
 'main_files_written':False,'original_files_written':False}
p=D/'canonical-independent-review.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'status':out['status'],'comparisons':results},indent=2))
