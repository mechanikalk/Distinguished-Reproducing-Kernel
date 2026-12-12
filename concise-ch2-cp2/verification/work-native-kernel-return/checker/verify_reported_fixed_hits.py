"""Independently replay all selected fixed-provider reports from local and full graphs."""
from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;R=D.parents[2];A=R/'verification/native-kernel-return-canonical-checkpoint'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pre=read(D/'final-preflight.json');contract=read(D/'native-kernel-return-final-contract.json')
assert pre['status']=='passed-sealed155-checker-preflight' and pre['checker_sha256']==sha(D/'check_concise.py') and pre['contract_sha256']==sha(D/'native-kernel-return-final-contract.json')
raw={r['name']:r for r in read(A/'local-references-raw.json')};fixed=set(contract['fixed_suppliers']);full={r['root']:r for r in read(A/'routes.json')['routes']}
actual=pre['native_kernel_return_audit']['routes']|pre['native_kernel_return_audit']['diagnostics'];assert len(actual)==len(full)==67
results=[]
for root,row in actual.items():
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo+=raw[n]['type_references']+raw[n]['body_references']
 hits=sorted(seen&fixed);assert hits==row['fixed_suppliers_reached']==full[root]['fixed_suppliers_reached'],root
 expected=contract['route_specs'][root].get('fixed_suppliers_expected_present',[])
 assert row['fixed_suppliers_monitored_expected']==sorted(expected)
 results.append({'root':root,'actual_fixed_suppliers':hits,'monitored_expected':sorted(expected),'permitted_fixed_suppliers_outside_exclusions':sorted(set(hits)-set(expected))})
out={'status':'passed-exact-fixed-supplier-report-replay','checker_sha256':sha(D/'check_concise.py'),'preflight_sha256':sha(D/'final-preflight.json'),'canonical_full_routes_sha256':sha(A/'routes.json'),'selected_roots':67,'routes_with_fixed_hits':sum(bool(r['actual_fixed_suppliers']) for r in results),'routes_with_permitted_unmonitored_fixed_hits':sum(bool(r['permitted_fixed_suppliers_outside_exclusions']) for r in results),'rows':results,'scope':'Every selected report exposes actual fixed-provider dependencies, matching both fresh full imported evidence and an independent local TYPE/BODY closure. Monitored exceptions and permitted own-provider omissions remain distinguished.'}
(D/'fixed-supplier-report-replay.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='rows'},indent=2));print(sha(D/'fixed-supplier-report-replay.json'))
