from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;A=D/'audit';Q=D/'checkpoint';V=D/'reviews/structural-independent-review.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
v=read(V);assert v['status'] in {'passed','independent-audit-review-passed'} and not v.get('unresolved',[])
for p,h in v.get('reviewed_files',v.get('reviewed_sha256',{})).items():assert sha(Path(p))==h,p
co=read(D/'source-cohort.json');assert len(co['modules'])==3
for m,row in co['modules'].items():
 assert sha(D/(m+'.lean'))==row['source_sha256'];assert sha(D/(m+'.olean'))==row['artifact_sha256'];B=D/row['build'];r=read(B/'result.json')
 assert r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(B/'result.json')==row['build_result_sha256'];assert sha(B/'source.lean')==row['source_sha256'];assert sha(B/'inputs.json')==r['inputs_sha256']
r=read(A/'result.json');s=read(A/'summary.json');assert r['status']==s['status']=='passed';assert s['owned_count']==24 and s['owned_theorems']==21
assert r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert sha(A/'inputs.json')==r['inputs_sha256']
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
for row in read(A/'import-sidecars.json'):
 p=Path(row['path']);assert p.is_file()==row['exists']
 if row['exists']:assert sha(p)==row['sha256']
assert not Q.exists();files=[p for p in D.rglob('*') if p.is_file()];Q.mkdir();origins={}
for p in files:
 rel=p.relative_to(D);dest=Q/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dest);assert sha(p)==sha(dest);origins[str(rel)]={'path':str(p),'sha256':sha(p)}
summary={**s,'scope_details':read(D/'scope.json'),'independent_review_sha256':sha(V),'source_cohort_sha256':sha(D/'source-cohort.json'),'external_imports':'Actual source/primary/sidecar files bound by audit hashes and sidecar absence checks, not duplicated.'}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');pins={str(p.relative_to(Q)):sha(p) for p in Q.rglob('*') if p.is_file()}
manifest={'status':'frozen-private-quarter-turn-fixed-point-boundary','files':pins,'source_origins':origins,'modules':3,'owned_count':24,'owned_theorems':21,'main_written':False,'original_written':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');assert all(sha(Q/p)==h for p,h in pins.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'sha256':sha(Q/'manifest.json'),'files':len(pins)}),flush=True)
