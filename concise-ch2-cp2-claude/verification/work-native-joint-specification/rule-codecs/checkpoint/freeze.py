from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;Q=D/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not Q.exists();peer=D/'root-independent-review.json';assert sha(peer)=='c073a572b7bdedf099ad86d3d2240ef950109ccd3302b6c22d55833b7b6bdb35';r=read(peer);assert r['status']=='passed' and r['owned_count']==80 and r['all_owned_axioms_empty']
assert r['source_cohort_sha256']==sha(D/'source-cohort.json')
for f,h in r['evidence_hashes'].items():assert sha(D/'audit'/f)==h,f
assert sha(D/'root_review.py')==r['review_helper_sha256']
for item in read(D/'source-cohort.json')['modules']:
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:assert sha(D/(item['module']+ext))==item[key]
files=[p for p in D.rglob('*') if p.is_file()];Q.mkdir();origins={}
for p in files:
 rel=p.relative_to(D);out=Q/rel;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out);assert sha(out)==sha(p);origins[str(rel)]=str(p)
summary={**read(D/'audit/summary.json'),'independent_review_sha256':sha(peer),'scope':'Generic exact codecs for all scalar-reflection, normalization, computation and finite rules, with exact Sum composition and complete extended proof roundtrip. No target certificate, reproductive membership or scalar foundation closure supplied.','numeric_size_boundary':'Existing unary numeral payloads may be extremely large. Universal symbolic roundtrips and accepted-code transfer are proved; no complete large target numeral materialization or compactness claim.','main_written':False,'original_written':False}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');pins={str(p.relative_to(Q)):sha(p) for p in Q.rglob('*') if p.is_file()};manifest={'status':'passed','files':pins,'source_origins':origins,'modules':2,'owned_count':80,'all_owned_axioms_empty':True,'main_written':False,'original_written':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest':str(Q/'manifest.json'),'sha256':sha(Q/'manifest.json'),'files':len(pins)}))
