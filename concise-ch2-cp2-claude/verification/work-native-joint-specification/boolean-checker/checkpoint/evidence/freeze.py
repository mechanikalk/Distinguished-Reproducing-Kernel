from pathlib import Path
import hashlib,json,shutil,sys
B=Path(__file__).resolve().parent;J=B.parent;P=B/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());peer=Path(sys.argv[1]);r=read(peer);assert r['status'].startswith('passed') and r.get('unresolved',[])==[]
for area in ['audit','equivalence-audit','combined-audit']:
 result=read(B/area/'result.json');assert result['status']=='passed' and result['exit_code']==0 and result['bound_sources_artifacts_unchanged'] and result['all_actual_import_artifacts_bound']
 for k,h in read(B/area/'inputs.json')['files'].items():assert sha(Path(k))==h,(area,k)
assert read(B/'combined-audit/summary.json')['status']=='passed' and read(B/'combined-audit/variant-verification.json')['status']=='passed'
for name,row in read(B/'combined-source-cohort.json')['modules'].items():
 assert sha(B/(name+'.lean'))==row['source_sha256'] and sha(B/(name+'.olean'))==row['artifact_sha256'];assert sha(B/row['build']/'result.json')==row['result_sha256']
reviews=[(J/'elaboration/reviews/boolean-checker-source-review.json','source-three-review.json','aa5548235dc62baa1ca207828313bc135bde3d577574a57770c1bf415693a957'),(J/'elaboration/reviews/boolean-equivalence-source-review.json','equivalence-source-review.json','130b519a3c37d6d6d5751839103ceb4a0a12441ec31405b947f412fde3d456de'),(J.parent/'work-native-expansion-integration/mapping/next-joint-logic-review/boolean-audit-independent-review.json','prior-three-audit-review.json','6218c7d95814518b76ba68fa719707b1d73c9daa5b24d3e62b73a5ba80cd28c2')]
for p,_,h in reviews:assert sha(p)==h
paths=[p for p in sorted(B.rglob('*')) if p.is_file() and not p.is_relative_to(P)];assert not P.exists();P.mkdir();origins={}
def copy(p,q):
 q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
for p in paths:copy(p,P/'evidence'/p.relative_to(B))
for p,n,_ in reviews:copy(p,P/'reviews'/n)
copy(peer,P/'reviews/combined-auditor-policy-review.json')
s=read(B/'combined-audit/summary.json');s.update({'package_status':'frozen-private-boolean-checker-with-exact-equivalence','all_four_sources_and_artifacts_included':True,'all_failed_attempts_retained':True,'prior_three_and_equivalence_only_audits_preserved':True,'main_or_original_files_written':False});(P/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file() and p!=P/'manifest.json'};m={'status':'frozen-private-native-joint-boolean-checker-checkpoint','files':files,'source_origins':origins,'modules':4,'actual_unique_owned_declarations':352,'core_empty_axiom_owners':21,'selected_routes':15,'overlapping_generated_names':35,'explicit_selected_body_variants':13,'main_written':False,'original_written':False,'scope':s['scope']};(P/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'path':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(files),'summary_sha256':sha(P/'summary.json')},indent=2))
