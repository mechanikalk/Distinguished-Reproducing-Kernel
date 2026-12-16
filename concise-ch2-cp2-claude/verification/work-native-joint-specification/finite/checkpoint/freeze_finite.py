from pathlib import Path
import hashlib
import json
import shutil

E=Path(__file__).resolve().parent;J=E.parent;F=J/'finite';Q=F/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
assert not Q.exists()
peer=E/'reviews/finite-rules-source-audit-review.json'
assert sha(peer)=='f366ed301d44461dc3dedc3d230e950d889d145674e656e4d2cb34fe575fe5b6'
review=read(peer)
assert review['status']=='passed-independent-finite-source-auditor-review' and review['unresolved']==[]
for p,h in review['reviewed_files'].items():assert sha(Path(p))==h,p
assert sha(E/'reviews/review_finite_rules.py')==review['review_helper_sha256']
summary=read(F/'audit/summary.json');run=read(F/'audit/result.json');co=read(F/'source-cohort.json')
assert summary['status']=='passed' and summary['owned_count']==68 and summary['selected_routes']==20
assert summary['source_cohort_sha256']==sha(F/'source-cohort.json')
assert summary['audit_result_sha256']==sha(F/'audit/result.json')
assert run['status']=='passed' and run['exit_code']==0
assert run['inputs_sha256']==sha(F/'audit/inputs.json')
assert all(run[n] for n in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound'])
assert '-DwarningAsError=true' in run['command']
for row in co['modules']:
    assert sha(F/(row['module']+'.lean'))==row['source_sha256']
    assert sha(F/(row['module']+'.olean'))==row['artifact_sha256']
    b=F/row['build'];r=read(b/'result.json')
    assert sha(b/'result.json')==row['build_result_sha256']
    assert r['exit_code']==0 and r['bound_inputs_unchanged']
    assert r['inputs_sha256']==sha(b/'inputs.json')
sources=[p for p in sorted(F.rglob('*')) if p.is_file()]
Q.mkdir();origins={}
def copy(p,dest):
    out=Q/dest;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out)
    assert sha(p)==sha(out);origins[str(out.relative_to(Q))]=str(p)
for p in sources:copy(p,p.relative_to(F))
copy(peer,'reviews/independent-review.json')
copy(E/'reviews/review_finite_rules.py','reviews/review_finite_rules.py')
copy(Path(__file__),'freeze_finite.py')
upstreams={}
for p in [J/'generic-checkpoint/manifest.json',J/'checkpoint/manifest.json']:
    assert p.exists();upstreams[str(p)]=sha(p);copy(p,Path('upstream-manifests')/(p.parent.name+'-manifest.json'))
summary={**summary,'independent_review_sha256':sha(peer),'upstream_manifests':upstreams,
 'strict_build_attempts':{row['module']:row['build'] for row in co['modules']},
 'preservation_scope':'Every pre-freeze file under the finite directory was copied byte-for-byte, including the isolated import forest, original-source origins, strict build helpers/inputs/logs/results and actual all-owned audit. All three strict builds and the one audit passed on their first recorded attempts.',
 'main_written':False,'original_written':False,'blanket_empty_axiom_claim':False}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'passed','files':files,'source_origins':origins,'modules':3,'fresh_owned_count':68,'owned_theorems':22,'selected_routes':20,'scope':summary['scope'],'main_written':False,'original_written':False,'blanket_empty_axiom_claim':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
assert all(sha(Q/p)==h for p,h in files.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(files)}))
