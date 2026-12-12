"""Exercise the additive policy on the frozen prototype graph, never a canonical/main audit."""
from pathlib import Path
from collections import Counter
from copy import deepcopy
import json,hashlib
D=Path(__file__).resolve().parent;Y=D.parent
P=Y/'checkpoint';A=P/'evidence/audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
manifest=read(P/'manifest.json')
for rel,h in manifest['files'].items():assert sha(P/rel)==h,rel
base_rows=read(Y.parent/'native-kernel-return-baseline/verification/concise-dependencies-raw.json')
raw=read(A/'full-graph.json');new=read(A/'all-owned-route-gates.json');specs=read(A/'route-specs.json')
ax=read(A/'owned-axioms.json');fresh={r['name']:r for r in ax['rows']};assert len(fresh)==len(new)==409
mods={r['module'] for r in fresh.values()}
kept={r['name'] for r in base_rows} | {r['name'] for r in raw if r['module'].startswith(('Concise','Drk.')) or r['module'] in mods}
rows=[]
for r in raw:
 if r['name'] not in kept:continue
 q=fresh.get(r['name']);rows.append({**r,'type_references':[n for n in r['type_references'] if n in kept],'body_references':[n for n in r['body_references'] if n in kept],
  'axioms_audited':q is not None,'axioms':sorted(q['builtin_axioms']) if q else []})
by={r['name']:r for r in rows}
for r in base_rows:
 if r['name'] not in by:rows.append(r);by[r['name']]=r
assert set(fresh)<=by.keys()
fixed=set(read(P/'evidence/mapping-policy/membership-route-contract.json')['fixed_suppliers'])
historical={r['name'] for r in read(A/'historical-supplier-inventory.json')}
assert len(fixed)==17 and len(historical)==233 and fixed|historical <= by.keys()
coremods=read(P/'summary.json')['core_modules']
def localize(all_specs):
 out=deepcopy(all_specs)
 for n,s in out.items():
  assert set(s['forbidden'])-{'sorryAx'}<=by.keys()
  empty=[p for p in s['forbidden_prefixes'] if not any(k.startswith(p) for k in by)]
  s['forbidden_prefixes']=[p for p in s['forbidden_prefixes'] if p not in empty]
  s['forbidden_prefixes_without_local_vertices']=empty
  if 'required' in s:
   assert set(s['required']+s['direct_body'])<=by.keys();s['external_required']=[]
 return out
specs=localize(specs);gates=localize(new)
contexts={}
for s in gates.values():
 if s['diagnostic_expected_present']:contexts.setdefault(s['diagnostic_kind'],set()).update(s['diagnostic_expected_present'])
contexts={k:sorted(v) for k,v in contexts.items()}
owned={n:{k:s[k] for k in ['module','kind','axioms']} for n,s in gates.items()}
source_paths={r['source']:'prototype-placeholder' for r in read(Y/'prototype-source-cohort-v2.json')['modules']}
all_owned=[r for r in rows if r['module']=='Concise' or r['module'].startswith('Concise.')]
census={'source_count':len(source_paths),'local_graph_rows':len(rows),'owned_declarations':len(all_owned),'owned_theorems':sum(r['kind']=='theorem' for r in all_owned),'namespace_theorems':sum(r['kind']=='theorem' and r['name'].startswith('Concise.') for r in rows)}
class AuditError(Exception):pass
scope={'AuditError':AuditError,'Counter':Counter,'FINAL_SOURCE_COHORT':sorted(source_paths),
 'NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS':sorted(n for n,v in owned.items() if v['module'] in coremods and v['kind']=='theorem' and n.startswith('Concise.')),
 'NATIVE_KERNEL_RETURN_SHARED_OWNED':{},'NATIVE_KERNEL_RETURN_CORE_MODULES':coremods,'NATIVE_KERNEL_RETURN_ROUTE_SPECS':specs,'NATIVE_KERNEL_RETURN_OWNED_GATES':gates,'NATIVE_KERNEL_RETURN_OWNED':owned,'NATIVE_KERNEL_RETURN_CENSUS':census,
 'NATIVE_KERNEL_RETURN_FIXED_SUPPLIERS':sorted(fixed),'NATIVE_KERNEL_RETURN_HISTORICAL_SUPPLIERS':sorted(historical),'NATIVE_KERNEL_RETURN_CONTEXT_KINDS':contexts,
 'NATIVE_KERNEL_RETURN_IMPORTED_EVIDENCE':{'prototype_manifest_sha256':sha(P/'manifest.json')},'NATIVE_KERNEL_RETURN_SCOPE':'Prototype policy replay only; not canonical/main evidence.'}
exec(compile((D/'native-kernel-return-audit-template.pyfrag').read_text(),str(D/'native-kernel-return-audit-template.pyfrag'),'exec'),scope)
geometry={'routes':{n:{'required_present':sorted(s['required']),'forbidden_absent':sorted(((set(s['forbidden'])&by.keys())|{k for k in by if any(k.startswith(p) for p in s['forbidden_prefixes'])})-set(s.get('fixed_suppliers_expected_present',[])))} for n,s in specs.items() if not s['diagnostic_only']}}
result=scope['native_kernel_return_audit'](rows,geometry,source_paths)
assert (result['owned_declaration_count'],result['route_count'],result['diagnostic_route_count'])==(409,35,32)
assert sum(bool(s['diagnostic_suppliers_reached']) for s in result['all_owned_routes'].values())==40
negative=[]
def reject(label,mutate_rows=None,mutate_config=None):
 bad=deepcopy(rows);saved={k:deepcopy(scope[k]) for k in ['NATIVE_KERNEL_RETURN_ROUTE_SPECS','NATIVE_KERNEL_RETURN_OWNED_GATES']}
 if mutate_rows:mutate_rows({r['name']:r for r in bad})
 if mutate_config:mutate_config(scope)
 try:scope['native_kernel_return_audit'](bad,geometry,source_paths)
 except AuditError as e:negative.append({'case':label,'rejected':True,'reason':str(e)})
 else:raise AssertionError('Accepted corruption: '+label)
 finally:scope.update(saved)
generic='Concise.NativeEqualityProblemMembership.accepted_sound';fixed_root='Concise.NativeFrameKernelMembership.solution_member_of_source'
oldlaw='Drk.FPL.CarriedAnchorFrame.companion_unique';target='Concise.NativeKernelReturnCore.kernel_accepted'
reject('generic TYPE imports old geometric law',lambda b:b[generic]['type_references'].append(oldlaw))
reject('generic TYPE imports fixed proof',lambda b:b[generic]['type_references'].append(target))
reject('frame existence imports retained cross-target fixed proof',lambda b:b[fixed_root]['type_references'].append(target))
reject('independence falsely allows fixed proof',mutate_config=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][generic]['fixed_suppliers_expected_present'].append(target))
reject('fixed proof relabeled as historical context',mutate_config=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][fixed_root]['diagnostic_expected_present'].append(target))
scalar=next(n for n,s in gates.items() if s['diagnostic_kind']=='inherited-scalar-section-support')
reject('scalar context erased',mutate_config=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][scalar].update(diagnostic_expected_present=[],diagnostic_kind='none'))
basis=next(n for n,s in gates.items() if s['diagnostic_kind']=='inherited-reproductive-basis-context')
reject('basis context erased',mutate_config=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][basis].update(diagnostic_expected_present=[],diagnostic_kind='none'))
core=next(n for n,s in owned.items() if s['module'] in coremods)
reject('core propext injected',lambda b:b[core].update(axioms=['propext']))
reject('fresh owned AX evidence erased',lambda b:b[core].update(axioms_audited=False))
reject('historical theorem omitted from exclusions',mutate_config=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][generic]['forbidden'].remove(oldlaw))
reject('fixed proof omitted from independent exclusions',mutate_config=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][generic]['forbidden'].remove(target))
out={'status':'passed-prototype-policy-replay','prototype_manifest_sha256':sha(P/'manifest.json'),'template_sha256':sha(D/'native-kernel-return-audit-template.pyfrag'),'new_owned_gates':409,'ordinary_routes':35,'diagnostic_routes':32,'context_owners':40,'negative_cases':negative,'canonical_evidence':False,'main_audit_claimed':False,'scope':'Frozen full prototype graph filtered to local declaration references solely to exercise new Python policy; no canonical owner/census inference and no old AX re-query.','audit':result}
(D/'prototype-policy-preflight.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['audit','negative_cases']},indent=2));print('negative',len(negative))
