from pathlib import Path
import json,hashlib,datetime
D=Path(__file__).parent;S=Path('/private/tmp/CH2RadialLogReadouts');B=Path('/private/tmp/CH2StructuralMembershipBaseline')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
for f in ['Concise/RadialLogReadouts-result.json','Audit-result.json','DraftExport-result.json','CanonicalExport-result.json']:
 assert read(D/f)['returncode']==0,f
old=read(D/'draft-raw.json');new=read(D/'canonical-raw.json');old={r['normalized_name']:r for r in old};new={r['normalized_name']:r for r in new}
assert len(old)==len(new)==26 and old.keys()==new.keys()
fields=['type','value','universes','kind']
comparison=[]
for n in sorted(old):
 equal={k:old[n][k]==new[n][k] for k in fields}
 assert all(equal.values()),(n,equal)
 comparison.append({'name':n,**equal})
axs=read(D/'owned-axioms.json');oldaxs={r['name'].replace('Concise.RadialLogReadoutsDraft.','Concise.RadialLogReadouts.'):r for r in read(S/'owned-axioms.json')}
assert len(axs)==len(oldaxs)==26
for r in axs:
 assert r['name'] in oldaxs
 assert r['kind']==oldaxs[r['name']]['kind'] and sorted(r['axioms'])==sorted(oldaxs[r['name']]['axioms'])
union=sorted({x for r in axs for x in r['axioms']});assert set(union)<={'propext','Classical.choice','Quot.sound'}
routes=read(D/'routes.json');assert len(routes)==7 and all(r['passed'] for r in routes)
inv=read(D/'source-inventory.json');assert len(inv)==22
log=(D/'Audit.log').read_text();assert 'All 26 owned declarations' in log and '7 routes passed' in log
for r in inv:assert r['name'] in log
pm=read(D/'preservation-map.json');assert sha(D/'Concise/RadialLogReadouts.lean')==pm['canonical_sha256']
assert (D/'Concise/RadialLogReadouts.lean').read_text()==(S/'RadialLogReadouts.lean').read_text().replace('Concise.RadialLogReadoutsDraft','Concise.RadialLogReadouts')
preservation={'status':'passed','scratch_owned':len(old),'canonical_owned':len(new),'all_types_bodies_universes_kinds_preserved':len(comparison),'all_axiom_sets_preserved':True,'generated_deduplication':None,'normalization':'Namespace substitution; expression metadata and bound-variable spellings erased. Binder info, dependent-let flags, universes, all expression constructors and referenced constants retained.','declarations':comparison}
(D/'preservation.json').write_text(json.dumps(preservation,indent=2)+'\n')
manifest={'status':'canonical-private-verification-passed-and-frozen','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'namespace':'Concise.RadialLogReadouts','canonical_source_path':str(D/'Concise/RadialLogReadouts.lean'),'canonical_source_sha256':sha(D/'Concise/RadialLogReadouts.lean'),'scratch_sources':{str(S/'RadialLogReadouts.lean'):sha(S/'RadialLogReadouts.lean')},'scratch_manifest_sha256':sha(S/'manifest.json'),'baseline_manifest_sha256':sha(B/'manifest.json'),'baseline_report_sha256':read(B/'manifest.json')['main_report_sha256'],'physical_baseline_compiled_files_verified':194,'source_named_signatures':22,'source_theorems':18,'owned_declarations':26,'owned_theorems':sum(r['kind']=='theorem' for r in axs),'all_owned_types_bodies_universes_preserved':26,'all_owned_axiom_sets_preserved':True,'all_owned_builtin_memo_equal':True,'generated_deduplication':None,'axiom_union':union,'required_forbidden_routes':7,'exact_source_transform':'Concise.RadialLogReadoutsDraft → Concise.RadialLogReadouts only, complete source bytes compared.','source_targets':read(S/'manifest.json')['source_targets'],'scope':'Two whole named radial kernel assertions, with four conservative formula components. Actual literal kernel, physical domains including zero, radial nonzero overlap, actual doubled compact/factor-two hyperbolic metric radii and geodesic support.','internal_solution_membership':'not-certified','boundaries':['No general all-pairs modulus/logarithm assertion; compact overlap may vanish.','No independently specified tensor/path-length identification.','No main source, cache, docs, staging, ledger or promotion mutation.'], 'future_mapping_counts':{'before':{'whole':30,'components':127},'after':{'whole':32,'components':131}},'artifacts':{}}
files=['Concise/RadialLogReadouts.lean','Concise/RadialLogReadouts.olean','Concise/RadialLogReadouts.log','Concise/RadialLogReadouts-result.json','Audit.lean','Audit.log','Audit-result.json','DraftExport.lean','DraftExport.log','DraftExport-result.json','CanonicalExport.lean','CanonicalExport.log','CanonicalExport-result.json','draft-raw.json','canonical-raw.json','owned-axioms.json','routes.json','route-config.json','source-inventory.json','source-scope.md','future-source-gap.md','preservation.json','preservation-map.json','LEAN_PATH','DRAFT_LEAN_PATH','run.py','freeze.py']
manifest['artifacts']={str(D/f):sha(D/f) for f in files}
manifest['independent_scratch_source_review']={'path':'/private/tmp/CH2EmptyInverseIntegration/radial-log-source-review.json','sha256':sha(Path('/private/tmp/CH2EmptyInverseIntegration/radial-log-source-review.json')),'status':'passed'}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('FROZEN',sha(D/'manifest.json'),manifest['owned_theorems'])
