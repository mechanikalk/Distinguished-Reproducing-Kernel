from pathlib import Path
import hashlib,json,shutil,sys
D=Path(__file__).resolve().parent;A=D/'audit';Q=D/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
peer=D/'reviews'/sys.argv[1]
assert peer.parent==D/'reviews' and not Q.exists()
review=read(peer)
assert review['status'] in {'passed','independent-audit-review-passed'} and not review.get('unresolved',[])
pins=review.get('reviewed_files',review.get('reviewed_sha256',{}));assert pins
for p,h in pins.items():assert sha(Path(p))==h,p
r=read(A/'result.json');s=read(A/'summary.json')
assert r['status']==s['status']=='passed' and s['owned_count']==14 and s['owned_theorems']==8
assert s['audit_result_sha256']==sha(A/'result.json') and r['inputs_sha256']==sha(A/'inputs.json')
assert r['sidecars_unchanged'] and not r['Mathlib_Drk_imports']
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
for row in read(A/'sidecars.json'):
    p=Path(row['path']);assert p.is_file()==row['exists']
    if row['exists']:assert sha(p)==row['sha256']
for p,row in read(A/'origins.json').items():assert sha(Path(p))==sha(Path(row['source']))==row['sha256']
b=read(D/'build-1/result.json');assert b['exit_code']==0 and b['bound_inputs_unchanged']
assert sha(D/'NativeJointOperatorCubic.lean')==b['source_sha256']
assert sha(D/'NativeJointOperatorCubic.olean')==b['artifact_sha256']
files=[p for p in D.rglob('*') if p.is_file() and '__pycache__' not in p.parts]
Q.mkdir();origins={}
for p in sorted(files):
    rel=p.relative_to(D);q=Q/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    assert sha(p)==sha(q);origins[str(rel)]={'path':str(p),'sha256':sha(p)}
(Q/'summary.json').write_text(json.dumps({**s,'independent_review_sha256':sha(peer)},indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in Q.rglob('*') if p.is_file()}
(Q/'manifest.json').write_text(json.dumps({'status':'frozen-derived-operator-powers-and-compact-cubic','files':files,'source_origins':origins,'scope':s['scope'],'limits':s['limits'],'main_written':False,'original_written':False},indent=2)+'\n')
assert all(sha(Q/p)==h for p,h in files.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'sha256':sha(Q/'manifest.json'),'files':len(files)}))
