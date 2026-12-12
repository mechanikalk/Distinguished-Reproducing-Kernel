from pathlib import Path
import hashlib,json,shutil,sys
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];Q=D/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
peer=Path(sys.argv[1]);expected=sys.argv[2]
assert not Q.exists() and sha(peer)==expected
review=read(peer);assert review['status'].startswith('passed') and review['unresolved']==[]
assert review['owned_count']==15 and review['selected_routes']==13
pins=review.get('reviewed_sha256',review.get('reviewed_files',{}));assert pins
for rel,h in pins.items():
    p=Path(rel) if Path(rel).is_absolute() else R/rel
    assert sha(p)==h,rel
summary=read(D/'audit/summary.json');assert summary['status']=='passed' and summary['owned_count']==15
assert summary['source_cohort_sha256']==sha(D/'source-cohort.json')
run=read(D/'audit/result.json');assert run['status']=='passed' and run['exit_code']==0
assert summary['audit_result_sha256']==sha(D/'audit/result.json')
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
copy(peer,'reviews/independent-review.json')
if 'review_helper_sha256' in review:
    hs=[p for p in peer.parent.glob('*.py') if sha(p)==review['review_helper_sha256']];assert len(hs)==1
    copy(hs[0],Path('reviews')/hs[0].name)
copy(J/'extended-codecs/checkpoint/manifest.json','upstream-manifests/extended-codecs-manifest.json')
summary={**summary,'independent_review_sha256':sha(peer),'historical_attempts':'The first checks build failed only because rewrite did not unfold the run abbreviation; exact source/log/input/result retained. The corrected proof uses explicit equality transitivity. The audit preparation guard rejected that failed build before collector dispatch; its helper and failure record remain. Authoritative checks-build-2 and sole actual audit passed.',
 'numeric_size_boundary':'This supplies exact mathematical Nat encodings and transfer theorems, not a claim that very large nested numeral payloads are compact or have been materialized. The inherited token wire format retains its existing numeral-size behavior.',
 'generic_codec_modified':False,'blanket_empty_axiom_claim':False}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'passed','files':files,'source_origins':origins,'modules':2,'owned_count':15,'scope':summary['scope'],'main_written':False,'original_written':False,'generic_codec_modified':False,'blanket_empty_axiom_claim':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');assert all(sha(Q/p)==h for p,h in files.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(files)}))
