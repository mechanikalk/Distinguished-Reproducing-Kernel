"""Reevaluate every baseline route and the proposed validity strengthening."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-construction-validity';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
newpath=R/'verification/incidence-validity-candidate-checkpoint/local-references-raw.json';new=read(newpath);oldpath=Q/'mapping/baseline111-local-raw.json';old=read(oldpath)
assert sha(oldpath)=='82eea74d4cdb74330a4e243c60e98f69d7a8f044b904ee82e5ad2452ab1607bf'
assert sha(R/'verification/incidence-validity-candidate-checkpoint/manifest.json')=='41f4a4fd4f86d16a39563c0da8cd8814858f2927c0332f3e55c125da16d4f025'
nb={r['name']:r for r in new};ob={r['name']:r for r in old};assert len(nb)==len(new) and len(ob)==len(old)==10898
missing=sorted({n for r in new for key in ['type_references','body_references'] for n in r[key]}-nb.keys());assert not missing,missing
pres=read(D/'preservation.json');retired=set(pres['missing_from_new_environment']);changed=set(pres['allowed_changed_bodies'])
assert ob.keys()-nb.keys()==retired
newnames=nb.keys()-ob.keys();assert len(newnames)==16 and all(nb[n]['module']=='Concise.IncidenceValidity' for n in newnames)
assert len(new)==10913
body_changes=[]
for n,r in ob.items():
 if n in retired:continue
 nr=nb[n]
 assert nr['module']==r['module'] and sorted(nr['type_references'])==sorted(r['type_references']),n
 if sorted(nr['body_references'])!=sorted(r['body_references']):body_changes.append(n)
assert set(body_changes)==changed
cache={}
def closure(root):
 if root in cache:return cache[root]
 seen=set();stack=[root]
 while stack:
  n=stack.pop()
  if n in seen:continue
  assert n in nb,n
  seen.add(n);stack+=nb[n]['type_references']+nb[n]['body_references']
 cache[root]=seen;return seen
report=read(R/'verification/incidence-validity-baseline/verification/concise-audit.json');prior_rows=[]
def walk(obj,path=()):
 if isinstance(obj,dict):
  if 'local_dependency_count' in obj and 'required_present' in obj and path[-1] in ob:
   reached=closure(path[-1]);prior_rows.append({'path':list(path),'root':path[-1],
    'old_dependency_count':obj['local_dependency_count'],'new_dependency_count':len(reached),
    'missing_old_required':sorted(set(obj['required_present'])-reached),
    'present_old_forbidden':sorted(set(obj.get('forbidden_absent',[]))&reached)})
  for k,v in obj.items():walk(v,path+(k,))
 elif isinstance(obj,list):
  for i,v in enumerate(obj):walk(v,path+(i,))
walk(report)
proposal=read(D/'gate-delta-validated.json');checks=[]
for row in proposal['rows']:
 reached=closure(row['root']);checks.append({'path':row['path'],'root':row['root'],
  'missing_proposed_required':sorted(set(row['proposed_required'])-reached),
  'present_proposed_forbidden':sorted(set(row['proposed_forbidden'])&reached),
  'new_dependency_count':len(reached)})
expected_missing={tuple(r['path']):r['removed_old_requirements'] for r in proposal['rows'] if r['removed_old_requirements']}
actual_missing={tuple(r['path']):r['missing_old_required'] for r in prior_rows if r['missing_old_required']}
assert actual_missing==expected_missing,(actual_missing,expected_missing)
assert all(not r['present_old_forbidden'] for r in prior_rows)
changed_counts=[r for r in prior_rows if r['old_dependency_count']!=r['new_dependency_count']]
assert {tuple(r['path']) for r in changed_counts}<={tuple(r['path']) for r in proposal['rows']}
result={'status':'passed-complete-old-gate-inventory-and-proposed-strengthening' if all(not r['missing_proposed_required'] and not r['present_proposed_forbidden'] for r in checks) else 'proposed-strengthening-needs-review',
 'new_graph_sha256':sha(newpath),'old_graph_sha256':sha(oldpath),
 'old_local_declarations':len(old),'new_local_declarations':len(new),'new_names':sorted(newnames),'retired':sorted(retired),
 'old_type_and_owner_records_preserved':len(ob)-len(retired),'exact_changed_body_reference_rows':sorted(body_changes),
 'all_baseline_route_records_checked':len(prior_rows),'missing_old_required':[{**r} for r in prior_rows if r['missing_old_required']],
 'present_old_forbidden':[],'changed_dependency_counts':changed_counts,'proposed_routes':checks,
 'gate_proposal_sha256':sha(D/'gate-delta-validated.json'),'main_files_written':False,
 'scope':'Final strict compiled local references and all555 prior audit-route records; fresh builtin axioms/full imported routes are independently pinned by final candidate manifest41f4a4fd. The original failed8 wrapper exclusions remain preserved in the first proposal; only the bounded validated successor is enforced here.'}
out=D/'final-graph-gate-review.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'old_route_records':len(prior_rows),'changed_counts':len(changed_counts),
 'strengthening_failures':[r for r in checks if r['missing_proposed_required'] or r['present_proposed_forbidden']],
 'output_sha256':sha(out)},indent=2))
