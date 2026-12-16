"""Seal the private140 checker only against complete canonical and preservation evidence."""
from pathlib import Path
import argparse,hashlib,json,re,os
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];A=R/'verification/native-datum-clauses-canonical-checkpoint';P=R/'verification/native-datum-clauses-preservation-checkpoint';B=R/'verification/native-datum-clauses-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--audit-manifest-sha',required=True);p.add_argument('--preservation-manifest-sha',required=True);args=p.parse_args()
assert not (D/'native-datum-final-contract.json').exists(),'Never overwrite a sealed contract'
for directory,h in [(A,args.audit_manifest_sha),(P,args.preservation_manifest_sha)]:
 assert sha(directory/'manifest.json')==h
 for rel,expected in read(directory/'manifest.json')['files'].items():
  target=directory/rel;assert target.resolve().is_relative_to(directory.resolve()) and not target.is_symlink() and sha(target)==expected,rel
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main130_sources_unchanged']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(A/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
base=read(B/'manifest.json');cohort=read(N/'canonical-source-cohort.json');sources=cohort['sources']
assert len(sources)==cohort['source_count']==140 and len(cohort['new_source_records'])==len(set(cohort['new_modules']))==10
assert {p for p,h in base['source_sha256'].items() if sources[p]!=h}=={'Concise.lean'}
assert set(sources)-set(base['source_sha256'])=={x['target'] for x in cohort['new_source_records']}
leaves={m.removeprefix('Concise.') for m in cohort['new_modules']}
for row in cohort['new_source_records']:
 proto=R/row['prototype'];target=N/'canonical-candidate'/row['target']
 assert sha(proto)==row['prototype_sha256'] and sha(proto.with_suffix('.olean'))==row['prototype_artifact_sha256']
 assert sha(target)==row['sha256']==sources[row['target']] and row['only_import_prefixes_changed']
 expected=re.sub(r'^import ([^\n]+)$',lambda m:'import '+' '.join('Concise.'+x if x in leaves else x for x in m[1].split()),proto.read_text(),flags=re.M)
 assert target.read_text()==expected,row['target']
for rel,h in sources.items():assert sha(N/'canonical-candidate'/rel)==h,rel
build=read(N/'canonical-build/result.json');bi=read(N/'canonical-build/inputs.json')
assert build['status']=='passed-private-canonical140-strict-build' and build['all140sources_and_main130sources_unchanged']
assert build['inputs_sha256']==sha(N/'canonical-build/inputs.json') and bi['canonical_sources']==sources and bi['main130_sources']==base['source_sha256']
assert len(build['results'])==11
for row in build['results']:
 assert row['exit_code']==0 and '-DwarningAsError=true' in row['command']
 target=N/'canonical-candidate'/(row['module'].replace('.','/')+'.lean')
 assert sha(target)==row['source_sha256'] and sha(target.with_suffix('.olean'))==row['artifact_sha256']
owned=read(A/'owned-contract.json');fresh=read(A/'owned-axioms.json');assert fresh['status']=='passed' and fresh['owned_count']==len(owned)==len(fresh['rows'])==327
for row in fresh['rows']:
 assert row['equal'] and row['builtin_axioms']==row['memoized_axioms']
 assert owned[row['name']]=={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms'])}
core_modules={'Concise.'+x for x in ['NativeIdealCore','NativeUniquePairCore','NativeUniquePairCodecs','NativeCompanionCore']}
core={n:v for n,v in owned.items() if v['module'] in core_modules};assert core==read(A/'new-core-owner-contract.json') and len(core)==174
assert all(not v['axioms'] for v in core.values()) and sum(v['kind']=='theorem' for v in core.values())==43
# Preserve old expressions exactly; new prototypes allow only the declared private module-prefix relocation.
old=read(P/'old-main-comparison.json');assert old['status']=='passed' and old['variant_rows']==len(old['rows'])==5192
baseline_owned={row['name'] for row in read(B/'verification/concise-dependencies-raw.json') if row['module']=='Concise' or row['module'].startswith('Concise.')}
assert {row['name'] for row in old['rows']}==baseline_owned
old_flags=['passed','raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch']
assert all(all(row[k] for k in old_flags) for row in old['rows'])
newrows=[]
for branch in ['old-main','ideal','unique-core','unique-semantics','codecs','root']:
 result=read(P/(branch+'-result.json'))
 assert result['exit_code']==0 and result['bound_sources_artifacts_unchanged'] and result['inputs_sha256']==sha(P/'inputs.json')
 assert '-DwarningAsError=true' in result['command']
 if branch!='old-main':
  comp=read(P/(branch+'-comparison.json'));assert comp['status']=='passed';newrows+=comp['rows']
assert len(newrows)==len({row['name'] for row in newrows})==327 and {row['name'] for row in newrows}==set(owned)
assert all(all(row[k] for k in ['passed','private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch']) for row in newrows)
for rel,h in read(P/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
refs=read(A/'global-reference-comparison.json');assert refs['status']=='passed' and refs['old_local_graph_rows_exact']==11835 and refs['old_rows_removed']==refs['old_rows_changed']==[] and refs['new_rows']==327
assert refs['canonical_raw_sha256']==sha(A/'local-references-raw.json') and refs['baseline_raw_sha256']==sha(B/'verification/concise-dependencies-raw.json')
routes=read(A/'routes.json');assert routes['status']=='passed' and routes['owned_count']==routes['all_owned_exclusion_count']==327
assert (routes['route_count'],routes['ordinary_route_count'],routes['diagnostic_route_count'],routes['numeric_helper_diagnostic_count'],routes['datum_context_diagnostic_count'])==(64,47,17,7,10)
assert routes['graph_sha256']==sha(A/'full-imported-graph.json') and routes['axioms_sha256']==sha(A/'owned-axioms.json')
assert routes['route_specs_sha256']==sha(A/'full-route-specs.json') and routes['all_owned_gate_sha256']==sha(A/'all-owned-route-gates.json')
local_specs=read(A/'route-specs.json');local_gates=read(A/'local-all-owned-route-gates.json');assert len(local_specs)==64 and set(local_gates)==set(owned)
local_names={row['name'] for row in read(A/'local-references-raw.json')}
for full_file,local in [('full-route-specs.json',local_specs),('all-owned-route-gates.json',local_gates)]:
 full=read(A/full_file);assert full.keys()==local.keys()
 for name,spec in full.items():
  ls=local[name]
  assert set(ls['forbidden'])==set(spec['forbidden'])&local_names
  assert set(ls['diagnostic_expected_present'])==set(spec['diagnostic_expected_present'])
  visible={p for p in spec['forbidden_prefixes'] if any(n.startswith(p) for n in local_names)}
  assert set(ls['forbidden_prefixes'])==visible
  assert set(ls['forbidden_prefixes_without_local_vertices'])==set(spec['forbidden_prefixes'])-visible
  if 'required' in spec:
   assert ls['required']==[n for n in spec['required'] if n in local_names]
   assert ls['direct_body']==[n for n in spec['direct_body'] if n in local_names]
   assert ls['external_required']==spec['external_required']
pre=read(D/'canonical-data-preflight.json');assert pre['old_route_records_preserved']==819 and not pre['old_guard_changes'] and not pre['old_dependency_count_changes']
assert pre['canonical_graph_sha256']==sha(A/'local-references-raw.json') and pre['fresh_owned_axioms_sha256']==sha(A/'owned-axioms.json')
c=read(A/'census.json');census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules']
files=[N/'canonical-source-cohort.json',N/'canonical-build/inputs.json',N/'canonical-build/result.json',A/'manifest.json',P/'manifest.json',D/'canonical-data-preflight.json',D/'baseline-route-inventory.json',D/'root-direction-contract-review.json',N/'mapping/checker-review/template-independent-review.json',N/'mapping/checker-review/template-guard-supplement.json']
files += [A/f for f in ['inputs.json','Audit-result.json','owned-axioms.json','owned-contract.json','new-core-owner-contract.json','local-references-raw.json','full-imported-graph.json','route-specs.json','full-route-specs.json','local-all-owned-route-gates.json','all-owned-route-gates.json','module-exclusions.json','routes.json','census.json','global-reference-comparison.json']]
files += [P/'inputs.json',P/'old-main-comparison.json']+[P/(b+'-result.json') for b in ['old-main','ideal','unique-core','unique-semantics','codecs','root']]+[P/(b+'-comparison.json') for b in ['ideal','unique-core','unique-semantics','codecs','root']]
contract={'status':'sealed-canonical-contract','main_applied':False,'baseline_checker_sha256':sha(D/'baseline/check_concise.py'),'baseline_manifest_sha256':sha(B/'manifest.json'),'template_sha256':sha(D/'native-datum-audit-template.pyfrag'),'inputs_sha256':{os.path.relpath(p,N):sha(p) for p in files},'sources_sha256':sources,'census':census,'route_specs':local_specs,'new_owned_contract':owned,'all_owned_route_gates':local_gates,'new_core_owner_contract':core,'frozen_full_imported_route_evidence':{'path':str((A/'routes.json').relative_to(R)),'sha256':sha(A/'routes.json'),'scope':'Fresh canonical327 owned builtin/memo queries, full imported64 selected routes and327 all-owned supplier gates. Exact7 numeric-helper and10 original datum/history selected diagnostics remain explicit; imported-only exclusions are retained in the full evidence.'},'scope':'The encoded companion problem quantifies its scalar parameters and asserts an existentially unique pair satisfying the actual orthogonality and determinant equations under a unit-direction premise. Generic equality-consequence and unique-pair checkers supply its proof; exact numeral codecs and actual scalar-section packet membership retain the whole sentence. Old source existence/history and numeric index context remain explicit diagnostics. Complex scalar/field and Lean logical foundations remain; this is not the entire datum Specification or primitive global uniqueness.','raw_preservation':'All5192 old declarations preserve raw types/bodies/universes/kinds/metadata/owners; all327 new prototype declarations preserve expressions modulo only structural private module-prefix relocation, without exceptions.','axiom_scope':'327 new declarations queried freshly; old5192 AX remains frozen130 evidence until full main audit.','foundation_checker_sha256':sha(D/'check_foundation_core.py'),'expected_fresh_foundation':{'modules':18,'declarations':base['foundation_declarations']+174,'theorems':base['foundation_theorems']+43},'expected_main_core_public_theorems':base['core_theorems']+43,'old_route_records_preserved':819}
(D/'native-datum-final-contract.json').write_text(json.dumps(contract,indent=2)+'\n');print(sha(D/'native-datum-final-contract.json'))
