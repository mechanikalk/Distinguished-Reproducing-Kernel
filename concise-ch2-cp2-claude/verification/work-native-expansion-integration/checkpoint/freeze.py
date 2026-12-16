from pathlib import Path
import hashlib,json,shutil,sys
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'canonical-audit';V=T/'canonical-preservation';M=T/'actual-main155-preservation';P=R/'verification/work-native-finite-expansions/checkpoint';F=R/'verification/native-kernel-return-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
reviews=[Path(x).resolve() for x in sys.argv[1:]];assert reviews
for p in reviews:assert read(p)['status']=='passed',p
assert read(T/'summary.json')['status']=='passed' and read(V/'preservation.json')['status']=='passed'
outputs=[]
for dest,kind in [(T/'preservation-checkpoint','preservation'),(T/'checkpoint','canonical')]:
 assert not dest.exists(),dest;dest.mkdir();origins={}
 def copy(p,rel):
  q=dest/rel;assert not q.exists(),q;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(q)==sha(p);origins[str(q.relative_to(dest))]=str(p)
 def tree(p,rel):
  for q in sorted(p.rglob('*')):
   if q.is_file():copy(q,Path(rel)/q.relative_to(p))
 if kind=='preservation':
  for p in V.iterdir():
   if p.is_file():copy(p,p.name)
  tree(M,'actual-main155')
  for n in ['prepare_preservation.py','run_preservation.py','prepare_actual_main.py','run_actual_main.py','finalize.py','freeze.py']:copy(T/n,'helpers/'+n)
  copy(T/'summary.json','summary.json');copy(T/'canonical-source-cohort.json','canonical-source-cohort.json');copy(F/'manifest.json','frozen155-canonical-manifest.json');copy(P/'manifest.json','prototype-manifest.json')
 else:
  for p in D.iterdir():
   if p.is_file():copy(p,'collector-census.json' if p.name=='census.json' else p.name)
  copy(D/'census-final.json','census.json');copy(D/'full-graph.json','full-imported-graph.json')
  tree(T/'candidate','candidate');tree(T/'build','canonical-build');tree(T/'aggregation-attempt-1','aggregation-attempt-1')
  for n in ['prepare_candidate.py','build_candidate.py','prepare_audit.py','run_audit.py','finalize.py','freeze.py','parent-copy-origins.json','canonical-source-cohort.json','summary.json']:copy(T/n,n)
  copy(V/'preservation.json','preservation.json');copy(V/'old-owned-preservation.json','old-owned-preservation.json');copy((T/'preservation-checkpoint/manifest.json'),'preservation-manifest.json')
  copy(F/'manifest.json','frozen155-canonical-manifest.json');copy(P/'manifest.json','prototype-manifest.json')
  # Preserve the pre-build preparation failure, without duplicating its partial copied dependency tree.
  for p in (T/'preparation-attempt-1').iterdir():
   if p.is_file():copy(p,'preparation-attempt-1/'+p.name)
 for i,p in enumerate(reviews):copy(p,f'independent-reviews/{i+1}-{p.name}')
 files={str(p.relative_to(dest)):sha(p) for p in sorted(dest.rglob('*')) if p.is_file()};manifest={'status':'passed','files':files,'file_count':len(files),'source_origins':origins,'summary_sha256':sha(dest/'summary.json'),'main_files_written':False,'original_files_written':False,'package_kind':('canonical166-exact-expression-preservation' if kind=='preservation' else 'canonical166-native-finite-expansion-plus-external-specification-assembly'),'source_modules':166,'new_owned_declarations':193,'shared_old_declarations':0,'old_owned_raw_preserved':5926,'old_local_graph_rows_exact':12569,'new_body_exceptions':[],'prototype_groups':{'native_finite_expansion_modules':10,'external_specification_assembly_modules':1},'scope':'Whole finite-expansion native statement and separately labelled external whole-Specification assembly; no joint numeric Specification member, primitive admission or foundation closure claim.'}
 if kind=='canonical':manifest.update(complete_canonical_sources_and_artifacts_included=True,preservation_manifest_sha256=sha(T/'preservation-checkpoint/manifest.json'),collector_output_aliases={'census.json':'collector-census.json'},aggregate_census='census.json')
 (dest/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
 for p in dest.rglob('*'):
  if p.is_file():p.chmod(0o444)
 outputs.append({'path':str(dest/'manifest.json'),'sha256':sha(dest/'manifest.json'),'file_count':len(files)})
print(json.dumps(outputs,indent=2))
