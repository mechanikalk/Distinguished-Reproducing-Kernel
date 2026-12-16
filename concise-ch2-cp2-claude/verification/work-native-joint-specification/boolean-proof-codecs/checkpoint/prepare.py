from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'imports').exists();(D/'imports').mkdir();origins={}
parents=[J/'extended-codecs/checkpoint/audit/imports',J/'boolean-checker/audit/imports']
for parent in parents:
    for p in sorted(parent.rglob('*')):
        if p.is_file():
            rel=p.relative_to(parent);out=D/'imports'/rel
            if out.exists():assert sha(p)==sha(out),(p,out)
            else:out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out)
            origins.setdefault(str(rel),[]).append({'path':str(p),'sha256':sha(p)})
prior=J/'extended-codecs/build.py'
src=prior.read_text().replace("imports=J/'finite/checkpoint/audit/imports'","imports=D/'imports'")
src=src.replace("J/'finite/checkpoint/manifest.json'","D/'import-origins.json'")
(D/'build.py').write_text(src)
(D/'import-origins.json').write_text(json.dumps({'origins':origins,'upstream_extended_manifest':{'path':str(J/'extended-codecs/checkpoint/manifest.json'),'sha256':sha(J/'extended-codecs/checkpoint/manifest.json')},'upstream_boolean_audit_result':{'path':str(J/'boolean-checker/audit/result.json'),'sha256':sha(J/'boolean-checker/audit/result.json')},'shared_artifacts_byte_identical':True},indent=2)+'\n')
print(json.dumps({'import_files':len(origins),'shared_imports':sum(len(v)>1 for v in origins.values())}))
