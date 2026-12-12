"""Seal only after strict canonical audit and explicitly scoped preservation review."""
from pathlib import Path
import argparse, hashlib, json
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1];A=Q/'canonical-audit';P=Q/'canonical-preservation'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--audit-manifest-sha',required=True);p.add_argument('--preservation-manifest-sha',required=True);args=p.parse_args()
assert not (D/'native-final-contract.json').exists(), 'Never rewrite sealed contracts'
for directory,digest in [(A,args.audit_manifest_sha),(P,args.preservation_manifest_sha)]:
 assert sha(directory/'manifest.json')==digest
 m=read(directory/'manifest.json')
 for rel,h in m['files'].items():
  target=directory/rel;assert target.resolve().is_relative_to(directory.resolve()) and not target.is_symlink() and sha(target)==h,rel
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main119_sources_unchanged']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for n,h in read(A/'inputs.json')['files'].items():assert sha(R/n)==h,n
cohort=read(Q/'canonical-source-cohort.json');assert len(cohort['sources'])==cohort['source_count']==130
baseline=read(Q.parent/'native-geometry-baseline/manifest.json')['source_sha256']
assert {n for n,h in baseline.items() if cohort['sources'][n]!=h}=={'Concise.lean'}
assert set(cohort['sources'])-set(baseline)=={r['target'] for r in cohort['new_source_records']}
assert len(cohort['new_source_records'])==len(set(cohort['new_modules']))==11
for rel,h in cohort['sources'].items():assert sha(Q/'canonical-candidate'/rel)==h,rel
build=read(Q/'canonical-build/result.json');assert build['all130sources_and_main119sources_unchanged'] and build['source_cohort_sha256']==sha(Q/'canonical-source-cohort.json')
assert len(build['rows'])==12 and all(r['exit_code']==0 and '-DwarningAsError=true' in r['command'] for r in build['rows'])
for r in build['rows']:assert sha((Q/'canonical-candidate'/r['source']).with_suffix('.olean'))==r['artifact_sha256']
owned=read(A/'owned-contract.json');fresh=read(A/'owned-axioms.json');assert fresh['status']=='passed' and fresh['owned_count']==len(owned)==len(fresh['rows'])==853
for r in fresh['rows']:
 assert r['equal'] and sorted(r['builtin_axioms'])==sorted(r['memoized_axioms'])
 assert owned[r['name']]=={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])}
core={'Concise.NativeGeometryCore','Concise.NativeQuadranceCore','Concise.NativeGeometryCodecs'}
assert sum(v['module'] in core for v in owned.values())==492
assert all(v['axioms']==[] for v in owned.values() if v['module'] in core)
routes=read(A/'routes.json');assert routes['status']=='passed' and routes['fresh_owned_queries']==853 and routes['enforced_route_count']==51 and routes['diagnostic_route_count']==2
specs=read(A/'route-specs.json');assert len(specs)==53
assert {n for n,v in specs.items() if v['diagnostic_only']}=={'Concise.NativeGeometryCarried.packet_output','Concise.NativeGeometryCarried.packet_history'}
for v in specs.values():
 assert v['diagnostic_expected_present']==(['Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'] if v['diagnostic_only'] else [])
review=D/'reviews/generated-helper-reelaboration-review.json';assert sha(review)=='25faf9a6dbba88fe6f65c9bc1942df206a8dee39dc5c9669f1ce6cf1dd450ff7'
r=read(review);assert r['status']=='passed' and r['unresolved']==[] and r['unique_new_body_exceptions']==2 and r['old_raw_body_preserved']==4339
for n,h in r['reviewed_files'].items():assert sha(Q/n)==h,n
metadata=read(D/'canonical-metadata-preflight.json');assert metadata['old_route_records_replayed']==715 and not metadata['old_guard_changes'] and not metadata['old_dependency_count_changes']
assert metadata['canonical_local_graph']['sha256']==sha(A/'local-references-raw.json')
c=read(A/'census.json');assert c['status']=='passed';census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules']
files=[Q/'canonical-source-cohort.json',Q/'canonical-build/result.json',A/'manifest.json',P/'manifest.json',review,D/'canonical-metadata-preflight.json',D/'baseline-route-inventory.json',Q/'mapping/checker-review/template-independent-review.json']
files += [A/n for n in ['inputs.json','Audit-result.json','local-references-raw.json','owned-axioms.json','owned-contract.json','module-exclusions.json','route-specs.json','full-route-specs.json','routes.json','census.json']]
contract={'status':'sealed-canonical-contract','main_applied':False,'baseline_checker_sha256':sha(D/'baseline/check_concise.py'),'template_sha256':sha(D/'native-audit-template.pyfrag'),
 'inputs_sha256':{str(p.relative_to(Q)):sha(p) for p in files},'sources_sha256':cohort['sources'],'census':census,'route_specs':specs,'new_owned_contract':owned,'module_exclusions':read(A/'module-exclusions.json'),
 'frozen_full_imported_route_evidence':{'path':str((A/'routes.json').relative_to(R)),'sha256':sha(A/'routes.json'),'scope':'Frozen canonical full imported routes, all853 owned supplier exclusions and exact two original-context diagnostics; distinct from current local main checks.'},
 'scope':read(D/'contract-plan.json')['scope_text'],'raw_body_preservation_boundary':{'old4339':'All raw bodies preserved','new853':'Ordinary private-module relocation for851 unique owners; exactly two new generated eq_def bodies are explicitly reviewed re-elaborations, not asserted equivalent.','review':{'path':str(review.relative_to(R)),'sha256':sha(review)}},
 'axiom_scope':'Fresh builtin/memo queries for853 new owners. Old4339 AX metadata remains baseline evidence until the complete main audit runs.',
 'foundation_checker_sha256':sha(D/'check_foundation_core.py')}
(D/'native-final-contract.json').write_text(json.dumps(contract,indent=2)+'\n');print(sha(D/'native-final-contract.json'))
