from pathlib import Path
from collections import deque,Counter
import json,hashlib
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];proposal=R/'verification/work-native-kernel-return/mapping/next-finite-expansion-review/source-route-proposal.json'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['all_actual_imported_modules_bound'] and run['inputs_sha256']==sha(D/'inputs.json')
for p,h in read(D/'inputs.json')['files'].items():assert sha(Path(p))==h,p
peer=read(proposal);generic=read(D/'generic-route-proposal.json');assert peer['status']==generic['status']=='passed' and not peer['failures'] and not generic['failures']
assert peer['graph_sha256']==sha(D/'full-graph.json')
for p,h in peer['sources'].items():assert sha(Path(p))==h,p
G={r['name']:r for r in read(D/'full-graph.json')};gates=read(D/'all-owned-route-gates.json');diagnostics={r['name']:r for r in read(D/'route-diagnostics.json')['rows']};owner_report=read(D/'all-owned-policy.json');pred=read(D/'inherited-context-preservation.json');old={r['name'] for r in read(D/'monitored-historical-supplier-inventory.json')};fixed=set(read(D/'fixed-supplier-inventory.json'))
assert len(gates)==193 and owner_report['context_bearing_owners']==38 and owner_report['fixed_independent_owners']==180
assert not set(peer['routes'])&set(generic['routes']);seeds=generic['routes']|peer['routes'];assert len(seeds)==60
policy_labels={'clean':'none','origin-normalization':'inherited-scalar-section-support','pullback-definition-support':'definitional-linear-map-fields','inherited-member-basis':'inherited-reproductive-basis-context','inherited-member-basis-and-origin':'inherited-basis-and-scalar-context','expansion-existence-and-pullback-support':'definitional-fields-and-finite-presentation-existence','specification-and-expansion-support':'definitional-fields-numeric-index-and-finite-presentation-existence','specification-and-expansion-existence':'numeric-index-and-finite-presentation-existence'}
def walk(root):
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo+=G[n]['dependencies']
 return seen
def path(root,target):
 q=deque([root]);prev={root:None}
 while q:
  n=q.popleft()
  if n==target:break
  for z in G[n]['dependencies']:
   if z in prev:continue
   k='TYPE' if z in G[n]['type_references'] else 'BODY' if z in G[n]['body_references'] else 'CONSTRUCTOR';prev[z]=(n,k);q.append(z)
 assert target in prev;out=[];n=target
 while prev[n]:
  p,k=prev[n];out.append({'from':p,'edge':k,'to':n});n=p
 return out[::-1]
# Repeat the complete frozen owner policy before selecting the theorem routes.
for n,g in gates.items():
 reach=walk(n);expected=set(g['diagnostic_expected_present']);allowed=set(g['fixed_suppliers_expected_present'])
 assert reach&old==expected and reach&fixed==allowed and reach&set(g['forbidden'])==expected|allowed
 assert not any(any(x.startswith(p) for p in g['forbidden_prefixes']) for x in reach)
 if g['fixed_certificate_independence']:assert not allowed and not reach&fixed
specs={};results=[]
for n,s in seeds.items():
 g=gates[n];reach=walk(n);required=set(s['required']);direct=set(s['direct_body']);expected=set(g['diagnostic_expected_present']);allowed=set(g['fixed_suppliers_expected_present'])
 assert required<=reach,(n,'required',required-reach)
 assert direct<=set(G[n]['body_references']),(n,'direct',direct-set(G[n]['body_references']))
 if n in peer['routes']:
  policy=s['historical_context_policy']
  if policy.startswith('predecessor-'):
   assert n in pred['rows'] and policy=='predecessor-'+n.rsplit('.',1)[1] and g['diagnostic_kind']=='exact-inherited-source-admission-history'
   assert sorted(expected)==pred['rows'][n]['historical_suppliers']
  else:assert g['diagnostic_kind']==policy_labels[policy]
  assert s['fixed_certificate_independence']==g['fixed_certificate_independence'] and sorted(s['observed_fixed_suppliers'])==sorted(allowed)
 spec=dict(s,forbidden=g['forbidden'],forbidden_prefixes=g['forbidden_prefixes'],diagnostic_expected_present=sorted(expected),diagnostic_only=bool(expected),diagnostic_kind=g['diagnostic_kind'],fixed_certificate_independence=g['fixed_certificate_independence'],fixed_suppliers_expected_present=sorted(allowed),auxiliary_assembly=g['auxiliary_assembly'])
 specs[n]=spec
 results.append({'root':n,'group':s['group'],'passed':True,'required_present':sorted(required),'direct_body_required_present':sorted(direct),'full_dependency_count':len(reach),'historical_suppliers_reached':sorted(expected),'fixed_suppliers_reached':sorted(allowed),'diagnostic_only':bool(expected),'diagnostic_kind':g['diagnostic_kind'],'fixed_certificate_independence':g['fixed_certificate_independence'],'auxiliary_assembly':g['auxiliary_assembly'],'historical_paths':{x:path(n,x) for x in sorted(expected)},'fixed_paths':{x:path(n,x) for x in sorted(allowed)}})
report={'status':'passed','source_cohort_sha256':sha(Z/'prototype-source-cohort.json'),'audit_result_sha256':sha(D/'Audit-result.json'),'graph_sha256':sha(D/'full-graph.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'source_route_proposal':{'path':str(proposal.relative_to(R)),'sha256':sha(proposal)},'generic_route_proposal_sha256':sha(D/'generic-route-proposal.json'),'owner_policy_sha256':sha(D/'all-owned-route-gates.json'),'inherited_context_preservation_sha256':sha(D/'inherited-context-preservation.json'),'owned_count':193,'prototype_owned_count':185,'auxiliary_owned_count':8,'all_owned_gate_count':193,'context_bearing_owners':38,'fixed_provider_owners':13,'fixed_independent_owners':180,'core_owned_count':63,'core_theorems':19,'core_axiom_union':[],'source_header_count':120,'selected_route_count':len(results),'ordinary_route_count':sum(not r['diagnostic_only'] for r in results),'diagnostic_route_count':sum(r['diagnostic_only'] for r in results),'auxiliary_selected_routes':sum(r['auxiliary_assembly'] for r in results),'historical_actual_theorem_inventory':263,'historical_known_monitored_inventory':323,'configured_historical_modules':12,'actual_imported_historical_modules':10,'routes':results,'all_owned_routes':owner_report['rows'],'scope':'Z gives a generic arbitrary-length finite-sum syntax/checker, exact complete codecs/native scalar-section semantics, whole finite-expansion equivalence and actual reproduction. W separately assembles unique full source Specification from arbitrary accepted companion and expansion proofs, with shared companion/output; no joint numeric Specification is claimed. Pure entailments exclude old target laws and fixed providers; exact definition, finite-presentation existence, scalar/basis and inherited history contexts remain explicit. No foundational or primitive global uniqueness closure claimed.'}
assert report['ordinary_route_count']==27 and report['diagnostic_route_count']==33 and report['auxiliary_selected_routes']==7
(D/'route-specs.json').write_text(json.dumps(specs,indent=2)+'\n');(D/'routes.json').write_text(json.dumps(report,indent=2)+'\n')
print({k:v for k,v in report.items() if k not in ['routes','all_owned_routes','source_route_proposal']});print('routes_sha256',sha(D/'routes.json'))
