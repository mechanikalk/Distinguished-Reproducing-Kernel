#!/usr/bin/env python3
"""Adapt the reviewed integration plan to the existing strict runner schema."""
import hashlib,json,shutil
from pathlib import Path

D=Path(__file__).resolve().parent;B=D/'strict-build';S=B/'source-root'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda p,d:p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
plan_path=D/'build-plan.json';p=json.loads(plan_path.read_text())
review=D/'root-build-plan-review.json'
assert sha(review)=='f01302f781dd223e15768f4a15f348214f97ba8882b9d2e67cfbbd1ec3b2e7d1'
assert sha(plan_path)=='226246f42e3a262371bf18b2a88a29d607d30685b4de5b283639a3d9fce26e9a'
S.mkdir();modules=[];source_origins={}
for i,item in enumerate(p['modules']):
    src=Path(item['source']);assert sha(src)==item['source_sha256'],src
    rel=Path(*item['module'].split('.')).with_suffix('.lean');dst=S/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dst);assert sha(dst)==item['source_sha256']
    source_origins[str(dst)]={'candidate_source':str(src),'sha256':sha(dst)}
    modules.append({'id':str(i),'module':item['module'],'source':str(rel),'source_sha256':sha(dst),
        'dependencies':item['project_dependencies'],'kind':'validation'})
compat=D/'compatibility/inputs.json';c=json.loads(compat.read_text());by_path={x['path']:x for x in c['sidecars']}
files={};absences=[]
for name,item in p['external_artifact_catalog'].items():
    a=Path(item['path']);assert sha(a)==item['sha256'],a;files[str(a)]=item['sha256']
    for suffix in ['.olean.private','.olean.server','.ilean','.ir']:
        q=a.with_suffix(suffix);row=by_path[str(q)]
        assert q.exists()==row['exists'],q
        if row['exists']:
            assert sha(q)==row['sha256'],q;files[str(q)]=row['sha256']
        else:absences.append(str(q))
roots=p['LEAN_PATH'].split(':')[1:]
assert all('/.lake/packages/' in q or '/manual-toolchains/' in q for q in roots)
save(B/'external-catalog.json',{'scope':'Reviewed actual external import union and all four existing/absent sidecars; no project artifacts.',
    'files':files,'absent_sidecars':sorted(set(absences)),'external_primaries':p['external_artifact_catalog'],
    'build_plan_sha256':sha(plan_path),'compatibility_inputs_sha256':sha(compat)})
(B/'external-LEAN_PATH').write_text(':'.join(roots)+'\n')
save(B/'plan.json',{'schema_version':1,'generated_root':str(S),'modules':modules,'stages':[],
    'toolchain':{'executable':p['compiler'],'sha256':p['compiler_sha256']},
    'integration_plan':str(plan_path),'integration_plan_sha256':sha(plan_path),
    'root_review_sha256':sha(review),'source_origins':source_origins})
save(B/'adapter-provenance.json',{'upstream_runner':str(D.parent/'work-native-joint-specification/compositional-build/runner.py'),
    'upstream_runner_sha256':sha(B/'upstream-runner.py'),'adapted_runner_sha256':sha(B/'runner.py'),
    'changes':'Replace recursive whole-visible-library catalog with the reviewed external actual-import catalog; bind all four sidecars and absent paths. Preserve strict stage engine and resume checks.',
    'flattening':'Byte-identical copies into module-name paths only; no source edits or declaration renames.',
    'source_count':len(modules),'external_primary_count':len(p['external_artifact_catalog']),
    'external_present_files':len(files),'external_absent_sidecars':len(set(absences)),
    'plan_sha256':sha(B/'plan.json'),'external_catalog_sha256':sha(B/'external-catalog.json'),
    'prepare_helper_sha256':sha(__file__)})
print(json.dumps({'status':'prepared','sources':len(modules),'external_primaries':len(p['external_artifact_catalog']),
    'external_present_files':len(files),'absent_sidecars':len(set(absences))}))
