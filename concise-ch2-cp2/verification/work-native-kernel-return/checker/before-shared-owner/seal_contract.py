"""Seal only the reviewed, strictly checked canonical155 evidence; never modify main."""
from pathlib import Path
from collections import defaultdict
import argparse,hashlib,json,re,os
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];B=R/'verification/native-kernel-return-baseline';T=Y/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--canonical-dir',type=Path,required=True);p.add_argument('--preservation-dir',type=Path,required=True);p.add_argument('--audit-manifest-sha',required=True);p.add_argument('--preservation-manifest-sha',required=True);args=p.parse_args();A=args.canonical_dir;P=args.preservation_dir
assert not (D/'native-kernel-return-final-contract.json').exists(),'Never overwrite sealed evidence'
for directory,h in [(A,args.audit_manifest_sha),(P,args.preservation_manifest_sha),(T,'3f7817303a171a35d23bfeebbb5e28e1f763425a5b4e99a1210731e97cefc864')]:
 assert sha(directory/'manifest.json')==h
 for rel,expected in read(directory/'manifest.json')['files'].items():
  target=directory/rel;assert target.resolve().is_relative_to(directory.resolve()) and not target.is_symlink() and sha(target)==expected,rel
assert sha(B/'manifest.json')=='e9b2c05580ca716eae664c28e3cb187a10019b2634c39fdc3eee68ec28a956ff'
base=read(B/'manifest.json');cohort=read(Y/'canonical-source-cohort.json');sources=cohort['sources']
assert sha(Y/'canonical-source-cohort.json')=='4614447d01dc6b9713e355dc0d571d18668fd21db60a09b3cb1019fdc9bb592b'
assert len(sources)==cohort['source_count']==155 and len(cohort['new_source_records'])==len(set(cohort['new_modules']))==15
assert {p for p,h in base['source_sha256'].items() if sources[p]!=h}=={'Concise.lean'}
assert set(sources)-set(base['source_sha256'])=={v['target'] for v in cohort['new_source_records']}
leaves={m.removeprefix('Concise.') for m in cohort['new_modules']}
for row in cohort['new_source_records']:
 proto=R/row['prototype'];target=Y/'canonical-candidate'/row['target']
 assert sha(proto)==row['prototype_sha256'] and sha(proto.with_suffix('.olean'))==row['prototype_artifact_sha256']
 assert sha(target)==row['sha256']==sources[row['target']] and row['only_import_prefixes_changed']
 expected=re.sub(r'^import ([^\n]+)$',lambda m:'import '+' '.join('Concise.'+x if x in leaves else x for x in m[1].split()),proto.read_text(),flags=re.M)
 assert target.read_text()==expected,row['target']
for rel,h in sources.items():assert sha(Y/'canonical-candidate'/rel)==h,rel
build=read(Y/'canonical-build/result.json');bi=read(Y/'canonical-build/inputs.json')
assert build['status']=='passed-private-canonical155-strict-build' and build['all155sources_and_main140sources_unchanged']
assert build['inputs_sha256']==sha(Y/'canonical-build/inputs.json') and bi['canonical_sources']==sources and bi['main140_sources']==base['source_sha256']
assert len(build['results'])==16
for row in build['results']:
 assert row['exit_code']==0 and '-DwarningAsError=true' in row['command']
 target=Y/'canonical-candidate'/(row['module'].replace('.','/')+'.lean')
 assert sha(target)==row['source_sha256'] and sha(target.with_suffix('.olean'))==row['artifact_sha256']
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['main140_sources_unchanged']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(A/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
owned=read(A/'owned-contract.json');fresh=read(A/'owned-axioms.json')
assert fresh['status']=='passed' and fresh['owned_count']==len(owned)==len(fresh['rows'])
assert set(owned)=={r['name'] for r in fresh['rows']}
for row in fresh['rows']:
 assert row['equal'] and row['builtin_axioms']==row['memoized_axioms']
 assert owned[row['name']]=={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms'])}
core_modules={'Concise.'+x for x in ['NativeEqualityCore','NativeEqualityProblemCore','NativeKernelReturnCore','NativeKernelReturnProblemCore','NativeFrameKernelCore','NativeEqualityCodecs']}
core={n:v for n,v in owned.items() if v['module'] in core_modules};assert core==read(A/'new-core-owner-contract.json') and all(not s['axioms'] for s in core.values())
old=read(P/'old-main-comparison.json');assert old['status']=='passed' and old['variant_rows']==len(old['rows'])==5519
oldraw=read(B/'verification/concise-dependencies-raw.json');baseline_owned={r['name'] for r in oldraw if r['module']=='Concise' or r['module'].startswith('Concise.')}
assert {r['name'] for r in old['rows']}==baseline_owned
assert all(all(r[k] for k in ['passed','raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch']) for r in old['rows'])
new=read(P/'prototype-comparison.json');assert new['status']=='passed' and len(new['rows'])==len(owned)==len({r['name'] for r in new['rows']})
assert {r['name'] for r in new['rows']}==set(owned)
assert all(all(r[k] for k in ['passed','private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch']) for r in new['rows'])
for branch in ['old-main','prototype']:
 result=read(P/(branch+'-result.json'))
 assert result['exit_code']==0 and result['bound_sources_artifacts_unchanged'] and result['inputs_sha256']==sha(P/'inputs.json') and '-DwarningAsError=true' in result['command']
for rel,h in read(P/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
raw=read(A/'local-references-raw.json');by={r['name']:r for r in raw};assert len(by)==len(raw)==12162+len(owned)
assert set(by)-{r['name'] for r in oldraw}==set(owned)
for r in oldraw:assert all(r[k]==v for k,v in by[r['name']].items()),r['name']
# Enforce exact prototype policy transport, not merely a newly passing weakened policy.
def relocate(n):
 for leaf in leaves:
  if n.startswith('_private.'+leaf+'.'):return '_private.Concise.'+n.removeprefix('_private.')
 return n
full_specs=read(A/'full-route-specs.json');full_gates=read(A/'all-owned-route-gates.json')
for filename,actual in [('route-specs.json',full_specs),('all-owned-route-gates.json',full_gates)]:
 proto=read(T/'evidence/audit'/filename);assert set(actual)=={relocate(n) for n in proto}
 for n,s in proto.items():
  expected={k:[relocate(x) for x in v] if isinstance(v,list) else ('Concise.'+v if k=='module' else v) for k,v in s.items()}
  got=actual[relocate(n)]
  assert all(got[k]==v for k,v in expected.items()),(filename,n)
  assert set(got)-set(expected)<={'external_required'},(filename,n,'unexpected fields')
local_specs=read(A/'route-specs.json');local_gates=read(A/'local-all-owned-route-gates.json')
for full,local in [(full_specs,local_specs),(full_gates,local_gates)]:
 assert full.keys()==local.keys()
 for n,s in full.items():
  ls=local[n];assert set(ls['forbidden'])==set(s['forbidden'])&(by.keys()|{'sorryAx'})
  visible={p for p in s['forbidden_prefixes'] if any(x.startswith(p) for x in by)}
  assert set(ls['forbidden_prefixes'])==visible and set(ls['forbidden_prefixes_without_local_vertices'])==set(s['forbidden_prefixes'])-visible
  unchanged=set(s)-{'forbidden','forbidden_prefixes','required','direct_body','external_required'}
  assert all(ls[k]==s[k] for k in unchanged),(n,'local policy field changed')
  if 'required' in s:
   assert ls['required']==[x for x in s['required'] if x in by] and ls['direct_body']==[x for x in s['direct_body'] if x in by]
   assert ls['external_required']==[x for x in s['required'] if x not in by]
routes=read(A/'routes.json');assert routes['status']=='passed'
assert len(local_specs)==67 and set(local_gates)==set(owned)
assert sum(not s['diagnostic_only'] for s in local_specs.values())==35 and sum(s['diagnostic_only'] for s in local_specs.values())==32
fixed=sorted(read(T/'evidence/mapping-policy/membership-route-contract.json')['fixed_suppliers'])
historical=sorted(r['name'] for r in read(T/'evidence/audit/historical-supplier-inventory.json'))
assert len(fixed)==17 and len(historical)==233 and set(fixed+historical)<=by.keys()
contexts=defaultdict(set)
for s in local_gates.values():
 if s['diagnostic_expected_present']:contexts[s['diagnostic_kind']].update(s['diagnostic_expected_present'])
contexts={k:sorted(v) for k,v in contexts.items()}
pre=read(D/'canonical-data-preflight.json')
assert pre['old_route_records_preserved']==930 and pre['old_native_datum_owner_gates_preserved']==327 and not pre['old_guard_changes'] and not pre['old_dependency_count_changes']
assert pre['canonical_graph_sha256']==sha(A/'local-references-raw.json') and pre['fresh_owned_axioms_sha256']==sha(A/'owned-axioms.json') and pre['canonical_run_sha256']==sha(A/'Audit-result.json')
c=read(A/'census.json');census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules']
assert census==pre['native_kernel_return_audit']['compiled_census'] and census['owned_declarations']==5519+len(owned)
review=read(Y/'mapping/checker-review/template-independent-review.json');assert review['status'].startswith('passed')
files=[Y/'canonical-source-cohort.json',Y/'canonical-build/inputs.json',Y/'canonical-build/result.json',A/'manifest.json',P/'manifest.json',T/'manifest.json',D/'canonical-data-preflight.json',D/'baseline-route-inventory.json',Y/'mapping/checker-review/template-independent-review.json',D/'prototype-policy-preflight.json',D/'baseline-independent-review.json']
files += [A/f for f in ['inputs.json','Audit-result.json','owned-axioms.json','owned-contract.json','new-core-owner-contract.json','local-references-raw.json','full-imported-graph.json','route-specs.json','full-route-specs.json','local-all-owned-route-gates.json','all-owned-route-gates.json','routes.json','census.json']]
files += [P/'inputs.json']+[P/(b+'-'+f+'.json') for b in ['old-main','prototype'] for f in ['comparison','result']]
core_public=sum(v['kind']=='theorem' and n.startswith('Concise.') for n,v in core.items())
contract={'status':'sealed-canonical-contract','main_applied':False,'baseline_checker_sha256':sha(D/'baseline/check_concise.py'),'baseline_manifest_sha256':sha(B/'manifest.json'),'template_sha256':sha(D/'native-kernel-return-audit-template.pyfrag'),
 'inputs_sha256':{os.path.relpath(p,Y):sha(p) for p in files},'sources_sha256':sources,'census':census,'route_specs':local_specs,'new_owned_contract':owned,'all_owned_route_gates':local_gates,'new_core_owner_contract':core,'fixed_suppliers':fixed,'historical_suppliers':historical,'context_kinds':contexts,
 'frozen_full_imported_route_evidence':{'path':str((A/'routes.json').relative_to(R)),'sha256':sha(A/'routes.json'),'scope':f'Fresh canonical{len(owned)} owned builtin/memo queries,67 full imported selected routes and all-owned supplier gates. Exact32 selected numeric/scalar/basis/admission/history diagnostics remain explicit; all17 fixed and233 historical suppliers retain reviewed direction policy.'},
 'scope':read(T/'summary.json')['boundary'],'raw_preservation':f'All5519 old declarations preserve raw types/bodies/universes/kinds/metadata/owners; all{len(owned)} new prototype declarations preserve expressions modulo only structural private module-prefix relocation, without exceptions.',
 'axiom_scope':f'{len(owned)} new declarations queried freshly; old5519 AX remains frozen140 evidence until full main audit.','foundation_checker_sha256':sha(D/'check_foundation_core.py'),
 'expected_fresh_foundation':{'modules':24,'declarations':base['foundation_declarations']+len(core),'theorems':base['foundation_theorems']+sum(v['kind']=='theorem' for v in core.values())},
 'expected_main_core_public_theorems':base['core_theorems']+core_public,'old_route_records_preserved':930,'old_native_datum_owner_gates_preserved':327}
(D/'native-kernel-return-final-contract.json').write_text(json.dumps(contract,indent=2)+'\n');print(sha(D/'native-kernel-return-final-contract.json'))
