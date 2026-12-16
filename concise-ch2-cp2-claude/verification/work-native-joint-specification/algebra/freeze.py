from pathlib import Path
import hashlib,json,shutil,sys
A=Path(__file__).resolve().parent;J=A.parent;D=A/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
peer=Path(sys.argv[1]);r=read(peer);assert r['status'].startswith('passed') and r.get('unresolved',[])==[]
assert read(A/'audit/result.json')['status']=='passed' and read(A/'audit/summary.json')['status']=='passed'
assert read(A/'audit/core-import-result.json')['status']=='passed'
cohort=read(A/'source-cohort.json')
for n,row in cohort['modules'].items():
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:assert sha(A/(n+ext))==row[key]
assert len(cohort['modules'])==3
for p,h in read(A/'audit/inputs.json')['files'].items():assert sha(Path(p))==h
source_review=J/'elaboration/reviews/scalar-reflection-structural-source-review.json';assert sha(source_review)=='dd357e06c247d52c64c6f20f611e8b99c10f2c3a1e29d559849f837df6e3b19a'
paths=[p for p in sorted(A.rglob('*')) if p.is_file() and not p.is_relative_to(D)]
assert not D.exists();D.mkdir();origins={}
for p in paths:
 rel=p.relative_to(A);q=D/'evidence'/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(q)==sha(p);origins[str(q.relative_to(D))]={'path':str(p),'sha256':sha(p)}
for p,name in [(peer,'auditor-policy-independent-review.json'),(source_review,'source-independent-review.json')]:
 q=D/'reviews'/name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);origins[str(q.relative_to(D))]={'path':str(p),'sha256':sha(p)}
s=read(A/'audit/summary.json');s['package_status']='frozen-private-scalar-reflection';s['all_three_sources_and_artifacts_included']=True;s['kernel_compute_correction_history']='Preserved old strict-sound well-founded reifier, failed kernel decide probes and explicit structural fixed-index failure. Generalized typed helper preserves scalar API and all context/atom policy; same19 tests subsequently kernel-pass.';s['no_blanket_axiom_free_semantics_claim']=True;s['main_or_original_files_written']=False
(D/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
files={str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file() and p!=D/'manifest.json'}
manifest={'status':'frozen-private-generic-scalar-reflection-checkpoint','files':files,'source_origins':origins,'modules':3,'owned_declarations':159,'actual_core_and_test_empty_axiom_owners':75,'semantic_model_laws_explicit':True,'main_written':False,'original_written':False,'scope':s['scope']}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in D.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json'),'files':len(files),'summary_sha256':sha(D/'summary.json')},indent=2))
