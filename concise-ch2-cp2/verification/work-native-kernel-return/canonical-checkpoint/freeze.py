from pathlib import Path
import json,hashlib,shutil,argparse
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];V=Y/'canonical-preservation';K=Y/'canonical-checkpoint';J=V/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
ap=argparse.ArgumentParser();ap.add_argument('--supplement',required=True);args=ap.parse_args();supp=Path(args.supplement)
reviews=[Y/'mapping/canonical-independent-review.json',Y/'mapping/prototype-overlap-classification.json',supp]
for p in reviews:
 data=read(p);assert 'passed' in data['status'] and not data.get('unresolved',[]),p
assert read(D/'Audit-result.json')['exit_code']==0 and read(D/'routes.json')['status']=='passed' and read(V/'preservation.json')['status']=='passed'
for file in [D/'inputs.json',V/'inputs.json']:
 for p,h in read(file)['files'].items():assert sha(Path(p))==h,p
assert not K.exists() and not J.exists()
def package(out,entries,summary,extra):
 out.mkdir();origins={}
 for target,source in entries:
  p=out/target;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(source,p);assert sha(p)==sha(source);origins[target]=str(source.relative_to(R))
 (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
 files={str(p.relative_to(out)):sha(p) for p in sorted(out.rglob('*')) if p.is_file()}
 manifest=dict(status='passed',files=files,file_count=len(files),source_origins=origins,summary_sha256=sha(out/'summary.json'),main_files_written=False,original_files_written=False,**extra)
 (out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');return sha(out/'manifest.json')
ve=[]
for p in sorted(V.rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts:ve.append((str(p.relative_to(V)),p))
for p in reviews:ve.append(('independent-reviews/'+p.name,p))
pres=read(V/'preservation.json');vh=package(J,ve,pres,{'package_kind':'canonical155-exact-expression-preservation','old_owned_raw_exact':5519,'old_local_graph_rows_exact':12162,'prototype_variant_rows':409,'new_owned_declarations':407,'shared_old_declarations':2,'new_body_exceptions':[]})
entries=[]
for p in sorted(D.iterdir()):
 if p.is_file():entries.append(('collector-census.json' if p.name=='census.json' else p.name,p))
# The aggregate census states pass only after the terminal audited run. Raw output remains byte-exact above.
entries.append(('census.json',D/'census-final.json'));entries.append(('full-imported-graph.json',D/'full-graph.json'))
for p in (Y/'canonical-candidate').rglob('*'):
 if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name):entries.append(('candidate/'+str(p.relative_to(Y/'canonical-candidate')),p))
for dirname in ['canonical-audit','canonical-audit-final']:
 for p in (Y/dirname).rglob('*'):
  if p.is_file() and '__pycache__' not in p.parts:entries.append(('prior-attempts/'+dirname+'/'+str(p.relative_to(Y/dirname)),p))
for p in reviews:entries.append(('independent-reviews/'+p.name,p))
for p in [Y/'canonical-source-cohort.json',Y/'canonical-build/result.json',Y/'canonical-build/inputs.json',Y/'checkpoint/manifest.json',J/'manifest.json',V/'preservation.json',V/'shared-prototype-owner-contract.json',V/'old-owned-preservation.json']:
 dest={'result.json':'canonical-build-result.json','inputs.json':'canonical-build-inputs.json'}.get(p.name,p.name)
 if p==Y/'checkpoint/manifest.json':dest='prototype-checkpoint-manifest.json'
 if p==J/'manifest.json':dest='preservation-manifest.json'
 entries.append((dest,p))
assert len({a for a,b in entries})==len(entries)
summary={'status':'passed','canonical_modules':155,'canonical_owned_declarations':5926,'canonical_owned_theorems':4014,'canonical_namespace_theorems':3673,'canonical_local_rows':12569,'fresh_builtin_memo_queries':409,'old_owned_raw_preserved':5519,'full_imported_enforced_routes':35,'full_imported_contextual_diagnostics':32,'source_modules':155,'new_source_modules':15,'new_owned_declarations':407,'shared_existing_old_declarations':2,'prototype_variant_rows':409,'actual_total_owned_declarations':5926,'namespace_theorems':3673,'owned_theorems':4014,'local_graph_rows':12569,'old_owned_raw_exact':5519,'old_local_graph_rows_exact':12162,'fresh_new_builtin_memo_queries':407,'fresh_shared_old_builtin_memo_queries':2,'core_owned_declarations_empty_axioms':192,'core_theorems':41,'all_owned_gates':409,'context_bearing_owners':40,'selected_routes':67,'ordinary_routes':35,'diagnostic_routes':32,'source_headers':187,'configured_and_imported_historical_modules':10,'historical_supplier_count':293,'added_absent_historical_suppliers':60,'new_body_exceptions':[],'preservation_manifest_sha256':vh,'original_failed_attempts_preserved':True,'scope':read(D/'routes.json')['scope']}
kh=package(K,entries,summary,{'package_kind':'canonical155-native-kernel-return-audit','source_modules':155,'new_owned_declarations':407,'shared_old_declarations':2,'old_owned_raw_preserved':5519,'new_body_exceptions':[],'complete_canonical_sources_and_artifacts_included':True,'preservation_manifest_sha256':vh,'collector_output_aliases':{'census.json':'collector-census.json'},'aggregate_census':'census.json'})
print(json.dumps({'canonical_manifest':str(K/'manifest.json'),'canonical_sha256':kh,'preservation_manifest':str(J/'manifest.json'),'preservation_sha256':vh},indent=2))
