from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];Q=D/'checkpoint'
M=R/'verification/work-native-expansion-integration/mapping/next-joint-logic-review'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not Q.exists()
review_paths=[M/'extended-codec-source-review.json',M/'extended-codec-audit-review.json']
expected=['ff6d10d53635d99aa6a7b73f58997563df84a620af4d382a66a9447fb867bcf9','1b2c48faf9c8114f3ec796352e556feb1bd2f3498cf3c7c88f16443a52f9283b']
for p,h in zip(review_paths,expected):
    assert sha(p)==h and read(p)['status'].startswith('passed') and read(p)['unresolved']==[]
ar=read(review_paths[1])
for rel,h in ar['reviewed_sha256'].items():assert sha(R/rel)==h,rel
helpers=[p for p in M.glob('*.py') if sha(p)==ar['review_helper_sha256']];assert len(helpers)==1
summary=read(D/'audit/summary.json');assert summary['status']=='passed' and summary['owned_count']==61 and summary['selected_routes']==24
assert summary['source_cohort_sha256']==sha(D/'source-cohort.json')
for row in read(D/'source-cohort.json')['modules']:
    assert sha(D/(row['module']+'.lean'))==row['source_sha256']
    assert sha(D/(row['module']+'.olean'))==row['artifact_sha256']
    assert sha(D/row['build']/'result.json')==row['build_result_sha256']
sources=[p for p in sorted(D.rglob('*')) if p.is_file()]
Q.mkdir();origins={}
def copy(p,dest):
    out=Q/dest;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out)
    assert sha(p)==sha(out);origins[str(out.relative_to(Q))]=str(p)
for p in sources:copy(p,p.relative_to(D))
for p in review_paths+helpers:copy(p,Path('reviews')/p.name)
for p in [J/'finite/checkpoint/manifest.json',J/'generic-checkpoint/manifest.json']:
    copy(p,Path('upstream-manifests')/(p.parent.parent.name+'-'+p.parent.name+'-manifest.json'))
summary={**summary,'modules':2,'independent_reviews':{str(p):sha(p) for p in review_paths},'historical_attempts':'The initial test-only build failed on pack qualification and an undeclared DigitsBounded decision instance. Its exact source/inputs/log/result are retained. Generic codec build1 and corrected test build2 are authoritative.','main_written':False,'original_written':False,'old_21_tag_codec_modified':False}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'passed','files':files,'source_origins':origins,'modules':2,'owned_count':61,'scope':summary['scope'],'main_written':False,'original_written':False,'blanket_empty_axiom_claim':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');assert all(sha(Q/p)==h for p,h in files.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(files)}))
