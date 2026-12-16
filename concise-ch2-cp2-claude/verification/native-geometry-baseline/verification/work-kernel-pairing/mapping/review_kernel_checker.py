"""Independent read-only final-checker review; writes only its private result."""
from pathlib import Path
from copy import deepcopy
import ast, hashlib, json

D=Path(__file__).resolve().parent;K=D.parent/'checker';R=D.parents[2]
read=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
names=['check_concise.py','kernel-final-contract.json','checker-preparation.json',
       'checker-preflight.json','seal_kernel_contract.py','prepare_kernel_checker.py',
       'preflight_kernel_checker.py','kernel-audit-template.pyfrag','check_concise.lower-staged.py',
       'lower-checker-contract.json','lower-checker-preflight.json','baseline/check_concise.py']
pins={n:sha(K/n) for n in names};main_before=sha(R/'verification/concise-audit.json')
lower_review=read(D/'lower-checker-independent-review.json')
assert lower_review['status']=='passed' and not lower_review['unresolved']
assert lower_review['reviewed_files']['check_concise.lower-staged.py']==pins['check_concise.lower-staged.py']
contract=read(K/'kernel-final-contract.json');A=D.parent/contract['audit_directory']
assert contract['status']=='sealed-canonical-contract'
assert contract['lower_checker_sha256']==pins['check_concise.lower-staged.py']
assert contract['template_sha256']==pins['kernel-audit-template.pyfrag']
for rel,h in contract['inputs_sha256'].items():assert sha(D.parent/rel)==h,rel
run=read(A/'Audit-result.json')
assert run['returncode']==0 and run['inputs_sha256']==sha(A/'run-inputs.json')
assert '-DwarningAsError=true' in run['command']
assert run['candidate119_sources_and_bound_artifacts_unchanged'] and run['main112_sources_unchanged']
assert run['full_main_axiom_audit_claimed'] is False

def tree(p):return ast.parse(p.read_text())
def functions(t):return {n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
old_tree=tree(K/'check_concise.lower-staged.py');new_tree=tree(K/'check_concise.py')
old,new=functions(old_tree),functions(new_tree)
added={'kernel_pairing_specs','kernel_pairing_audit'}
assert new.keys()-old.keys()==added and not old.keys()-new.keys()
template=functions(tree(K/'kernel-audit-template.pyfrag'))
for n in added:assert ast.dump(new[n])==ast.dump(template[n]),n
for n in old.keys()-{'audit','geometric_construction_audit'}:
 assert ast.dump(old[n])==ast.dump(new[n]),n
# Remove precisely the new loop from geometry, and the new report assignment
# from the audit driver. Every other statement must match the reviewed lower version.
geometry=deepcopy(new['geometric_construction_audit'])
insertions=[n for n in geometry.body if isinstance(n,ast.For) and
            'kernel_pairing_specs' in ast.unparse(n.iter)]
assert len(insertions)==1
geometry.body.remove(insertions[0]);assert ast.dump(geometry)==ast.dump(old['geometric_construction_audit'])
audit=deepcopy(new['audit'])
insertions=[n for n in audit.body if isinstance(n,ast.Assign) and
            isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and
            n.value.func.id=='kernel_pairing_audit']
assert len(insertions)==1
audit.body.remove(insertions[0]);assert ast.dump(audit)==ast.dump(old['audit'])
constants={'FINAL_SOURCE_COHORT','KERNEL_PAIRING_ROUTE_SPECS','KERNEL_PAIRING_OWNED',
           'KERNEL_PAIRING_CENSUS','KERNEL_PAIRING_SCOPE','KERNEL_PAIRING_IMPORTED_EVIDENCE'}
def unchanged_top(t):
 return [ast.dump(n) for n in t.body if not isinstance(n,ast.FunctionDef) and not
         (isinstance(n,ast.Assign) and any(isinstance(v,ast.Name) and v.id in constants for v in n.targets))]
assert unchanged_top(old_tree)==unchanged_top(new_tree)
def load(p):
 s={'__name__':'independent_final_checker_review','__file__':str(p)}
 exec(compile(p.read_text(),str(p),'exec'),s);return s
candidate,lower=load(K/'check_concise.py'),load(K/'check_concise.lower-staged.py')
for variable,key in [('KERNEL_PAIRING_ROUTE_SPECS','route_specs'),('KERNEL_PAIRING_OWNED','new_owned_contract'),
                     ('KERNEL_PAIRING_CENSUS','census'),('KERNEL_PAIRING_SCOPE','scope'),
                     ('KERNEL_PAIRING_IMPORTED_EVIDENCE','frozen_full_imported_route_evidence')]:
 assert candidate[variable]==contract[key]
assert candidate['FINAL_SOURCE_COHORT']==sorted(contract['sources_sha256'])
metadata=read(A/'local-references-raw.json');fresh=read(A/'owned-axioms.json')
assert fresh['status']=='passed' and len(fresh['rows'])==fresh['owned_count']==91
ax={r['name']:r for r in fresh['rows']};assert len(ax)==91
rows=[]
for r in metadata:
 assert 'axioms' not in r and 'axioms_audited' not in r
 a=ax.get(r['name'])
 if a:
  assert a['equal'] and a['builtin_axioms']==a['memoized_axioms']
  assert a['kind']==r['kind'] and a['module']==r['module']
 rows.append({**r,'axioms_audited':a is not None,'axioms':a['builtin_axioms'] if a else []})
by={r['name']:r for r in rows};assert len(by)==len(rows)==10982
geo=candidate['geometric_construction_audit'](rows)
kernel=candidate['kernel_pairing_audit'](rows,geo,contract['sources_sha256'])
oldgeo=lower['geometric_construction_audit'](rows)
assert len(geo['routes'])==295 and len(kernel['routes'])==50 and kernel['diagnostic_route_count']==1
assert all(geo['routes'][n]==v for n,v in oldgeo['routes'].items())
assert geo['routes'].keys()-oldgeo['routes'].keys()==kernel['routes'].keys()
assert len(candidate['certificate_route_audit'](rows))==122
assert candidate['incidence_validity_specs'](by)==lower['incidence_validity_specs'](by)
cache={}
def reached(root):
 if root not in cache:
  seen,pending=set(),[root]
  while pending:
   n=pending.pop()
   if n in seen:continue
   seen.add(n);pending.extend(by[n]['type_references']+by[n]['body_references'])
  cache[root]=seen
 return cache[root]
baseline=read(R/'verification/kernel-pairing-baseline/verification/concise-audit.json')
inventory=read(D/'baseline112-route-inventory.json')
specs=candidate['incidence_validity_specs'](by)
for record in inventory['rows']:
 oldrow=baseline
 for k in record['path']:oldrow=oldrow[k]
 root=record['root'];required=set(record['required_present']);forbidden=set(record['forbidden_absent'])
 direct={n for k,v in oldrow.items() if k.startswith('direct_body') and isinstance(v,list) for n in v}
 if record['path'][0]=='geometric_construction_audit':
  required=set(geo['routes'][root]['required_present']);forbidden=set(geo['routes'][root]['forbidden_absent'])
 elif record['path'][0]=='incidence_validity_audit':
  required=set(specs[root]['required']);forbidden=specs[root]['forbidden_expanded']
  assert direct==set(specs[root]['direct_body'])
 assert set(record['forbidden_absent'])<=forbidden
 assert required<=reached(root) and not forbidden&reached(root)
 assert direct<=set(by[root]['body_references'])
assert len(inventory['rows'])==608
diagnostic=kernel['diagnostics']['Concise.PairingMember.pairing_member_history']
assert diagnostic['diagnostic_suppliers_reached']==['Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis']
assert 'Concise.PairingMember.pairing_member_history' not in geo['routes']
negative=[]
def reject(label,action):
 try:action()
 except candidate['AuditError']:negative.append(label)
 else:raise AssertionError(label)
root=next(iter(candidate['KERNEL_PAIRING_OWNED']))
altered=[dict(r,axioms_audited=False) if r['name']==root else r for r in rows]
reject('Unaudited new owner',lambda:candidate['kernel_pairing_audit'](altered,geo,contract['sources_sha256']))
altered=[dict(r,axioms=['sorryAx']) if r['name']==root else r for r in rows]
reject('Unexpected new axiom',lambda:candidate['kernel_pairing_audit'](altered,geo,contract['sources_sha256']))
reject('Missing source',lambda:candidate['kernel_pairing_audit'](rows,geo,sorted(contract['sources_sha256'])[1:]))
for n,h in pins.items():assert sha(K/n)==h,n
assert sha(R/'verification/concise-audit.json')==main_before
out={'status':'passed','unresolved':[], 'reviewed_checker_sha256':pins['check_concise.py'],
 'reviewed_contract_sha256':pins['kernel-final-contract.json'],'reviewed_helpers_and_evidence':pins,
 'independent_review_helper_sha256':sha(Path(__file__)),
 'all608_baseline_routes_independently_replayed':True,'old_forbidden_removals':0,
 'geometry_routes':295,'kernel_routes':50,'explicit_history_diagnostics':1,
 'actual_fresh_axiom_rows_used':91,'new_owned_axiom_contracts':69,
 'negative_cases_rejected':negative,'main_report_unchanged':main_before,
 'scope':'Independent static bounded AST review plus read-only execution of current local graph gates using only91 actual fresh AX rows. No other old rows were presented as freshly audited; no full main audit or main mutation performed. The frozen full imported evidence separately enforces ContinuousAt.eventually_ne and full TYPE/BODY scope; one compact-history kernel-section dependency remains explicitly diagnostic.'}
p=D/'kernel-checker-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':'passed','review_sha256':sha(p)},indent=2))
