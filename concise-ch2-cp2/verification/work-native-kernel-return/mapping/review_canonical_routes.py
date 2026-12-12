from pathlib import Path
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';A=Y/'canonical-audit-v3';P=Y/'canonical-preservation';D=Y/'mapping';E=Y/'checkpoint/evidence/audit'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert read(D/'canonical-independent-review.json')['status']=='passed'
co=read(Y/'canonical-source-cohort.json');stems=[m.removeprefix('Concise.') for m in co['new_modules']]
def rename(s):
 if s in stems:return 'Concise.'+s
 for m in stems:
  if s.startswith('_private.'+m+'.'):return '_private.Concise.'+s[len('_private.'):]
 return s
def mapped(x):
 if isinstance(x,str):return rename(x)
 if isinstance(x,list):return [mapped(v) for v in x]
 if isinstance(x,dict):return {rename(k):mapped(v) for k,v in x.items()}
 return x
specs=read(A/'full-route-specs.json');gates=read(A/'all-owned-route-gates.json');oldspec=mapped(read(E/'route-specs.json'));oldgates=mapped(read(E/'all-owned-route-gates.json'))
oldhist={r['name'] for r in read(E/'historical-supplier-inventory.json')};hist={r['name'] for r in read(A/'historical-supplier-inventory.json')};add=hist-oldhist;assert len(oldhist)==233 and len(hist)==293 and oldhist<hist and len(add)==60
shared={'Concise.NativeGeometrySemantics.ContextHolds.eq_1','Concise.NativeIdealSemantics.EqHolds.eq_1'}
assert specs.keys()==oldspec.keys() and gates.keys()==oldgates.keys()
for actual,old in [(specs,oldspec),(gates,oldgates)]:
 for n,g in actual.items():
  expected=dict(old[n]);expected['forbidden']=sorted(set(expected['forbidden'])|add)
  if n in shared:expected['module']='Concise.NativeCompanionMeaning'
  assert g==expected,n
G={r['name']:r for r in read(A/'full-graph.json')};cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   x=todo.pop()
   if x in seen:continue
   seen.add(x);todo+=G[x]['dependencies']
  cache[n]=seen
 return cache[n]
fixed=set(read(A/'fixed-supplier-inventory.json'));assert len(fixed)==17
for n,g in gates.items():
 c=closure(n);expected=set(g['diagnostic_expected_present'])|set(g['fixed_suppliers_expected_present'])
 assert not c&add and c&hist==set(g['diagnostic_expected_present']) and c&fixed==set(g['fixed_suppliers_expected_present'])
 assert c&set(g['forbidden'])==expected
 assert not any(x.startswith(p) for x in c for p in g['forbidden_prefixes'])
 if g['fixed_certificate_independence']:assert fixed<=set(g['forbidden']) and not c&fixed
for n,s in specs.items():
 c=closure(n);assert (set(s['required'])|set(s.get('external_required',[])))<=c and set(s['direct_body'])<=set(G[n]['body_references'])
 assert c&hist==set(s['diagnostic_expected_present']) and c&set(s['forbidden'])==set(s['diagnostic_expected_present'])|set(s.get('fixed_suppliers_expected_present',[]))
 assert not any(x.startswith(p) for x in c for p in s['forbidden_prefixes'])
 if s['fixed_certificate_independence']:assert not c&fixed
routes=read(A/'routes.json');assert routes['status']=='passed' and (routes['owned_count'],routes['shared_owned_gate_count'],routes['all_owned_exclusion_count'],routes['route_count'],routes['ordinary_route_count'],routes['diagnostic_route_count'],routes['diagnostic_owned_count'])==(407,2,409,67,35,32,40)
for row in routes['routes']:
 n=row['root'];assert row['full_dependency_count']==len(closure(n))
 for target,steps in row['historical_paths'].items():
  cur=n
  for edge in steps:
   assert edge['from']==cur and edge['to'] in G[cur]['dependencies'];key={'TYPE':'type_references','BODY':'body_references','CONSTRUCTOR':'dependencies'}[edge['edge']];assert edge['to'] in G[cur][key];cur=edge['to']
  assert cur==target
ext=read(A/'historical-visibility-extension.json');assert ext['status']=='passed' and set(ext['additional_suppliers'])==add and ext['old_exclusions_removed']==[] and ext['diagnostics_changed']==[] and ext['fixed_supplier_policy_changed'] is False and ext['all_additional_suppliers_absent_from_all409_queried_closures']
pres=read(P/'preservation.json');old=read(P/'old-owned-preservation.json');sp=read(P/'shared-prototype-owner-contract.json');assert pres['status']=='passed' and pres['classification']=='exact-shared-owner-classification' and pres['new_body_exceptions']==[] and pres['type_or_body_equivalence_relaxations']==[]
assert pres['old_owned_raw_preserved']==pres['old_owned_raw_exact']==5519 and pres['old_local_rows_preserved']==pres['old_local_graph_rows_exact']==12162
assert pres['all_prototype_types_universes_kinds_metadata_preserved'] and pres['all_prototype_axiom_sets_preserved'] and pres['prototype_variant_rows']==409 and pres['unique_new_owners']==407 and pres['shared_existing_old_owners']==2
assert set(sp)==shared and all(r['classification_passed'] and r['existing_main_owner_preserved'] and not r['actual_new_declaration'] and r['raw_type_equal'] and r['raw_body_equal'] for r in sp.values())
assert old['status']=='passed' and old['old_owned_count']==5519 and old['fresh_old_axiom_queries']==2 and old['old_axiom_metadata_reused_without_fresh_query']==5517
oldlines=(R/'Concise.lean').read_text().splitlines();newlines=(Y/'canonical-candidate/Concise.lean').read_text().splitlines();i=oldlines.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.');assert newlines==oldlines[:i]+['import '+m for m in co['new_modules']]+['']+oldlines[i:]
files=[A/f for f in ['replay_contracts.py','routes.json','full-route-specs.json','route-specs.json','all-owned-route-gates.json','local-all-owned-route-gates.json','historical-visibility-extension.json','source-headers.json','census-final.json']]+[P/f for f in ['finalize.py','preservation.json','old-owned-preservation.json','shared-prototype-owner-contract.json']]
result={'status':'passed','unresolved':[],'reviewed_files':{str(p.relative_to(R)):sha(p) for p in files},'prior_collector_raw_AX_review':{'path':str((D/'canonical-independent-review.json').relative_to(R)),'sha256':sha(D/'canonical-independent-review.json')},'replayed':{'new_owners':407,'shared_old_owners':2,'all_owner_gates':409,'selected_routes':67,'ordinary_routes':35,'context_diagnostics':32,'context_owners':40,'old_raw_exact':5519,'old_local_exact':12162,'historical_suppliers':293,'only_new_historical_exclusions':60},'scope':['Exact original409/67 policy with private prefix relocation, two explicit old-owner classifications and only60 additive historical bans. No removed exclusions, changed diagnostic/fixed sets, or arbitrary-code target-supplier relaxation.','Each recorded historical TYPE/BODY/constructor path was independently checked against the actual complete graph.','All407 new plus2 shared builtin/memo queries and all5519 raw preservation are bound by prior independent review. Original409 strict owner predicate remains visibly failed; classification adds no raw expression equivalence exception.','Aggregate field aliases match precise original fields; umbrella changes exactly15 imports plus one blank line.','No main audit, foundation audit, application or finalization is claimed.'],'main_writes':False}
p=D/'canonical-routes-aggregate-independent-review.json';p.write_text(json.dumps(result,indent=2)+'\n');print(sha(p))
