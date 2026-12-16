#!/usr/bin/env python3
"""Bounded compatibility check. Never rebuild or write an upstream module."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

D=Path(__file__).resolve().parent
R=D.parent.parent
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,d): p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')

def main():
    manifest=D/'import-manifest.json'; m=json.loads(manifest.read_text())
    for rel,h in m['candidate_files'].items(): assert sha(D/'candidate'/rel)==h,rel
    snapshot=R/'provenance/source-snapshot.json'; pins=json.loads(snapshot.read_text())['files']
    drk={}
    for module,item in m['modules'].items():
        if module.startswith('Drk.'):
            rel='/'.join(module.split('.'))+'.lean'
            assert pins[rel]==item['source_sha256']==sha(D/'candidate'/rel),module
            drk[module]={'snapshot_key':rel,'sha256':pins[rel],
                'also_bound_by_selected_audit':item['source_bound_by_selected_audit']}
    save(D/'source-snapshot-binding.json',{'status':'passed','snapshot':str(snapshot),
        'snapshot_sha256':sha(snapshot),'Drk_sources':drk,
        'source_to_artifact_build_correspondence':'Not newly proved by this source snapshot; compatibility check reuses frozen audited artifacts.'})
    B=D/'compatibility'; B.mkdir(); A=B/'artifacts'; A.mkdir(); O=B/'outputs';O.mkdir()
    files={str(manifest):sha(manifest),str(__file__):sha(__file__),str(L/'bin/lean'):sha(L/'bin/lean'),
           str(snapshot):sha(snapshot)}
    sidecars=[]
    for module,item in m['modules'].items():
        q=Path(item['artifact_origin']);assert sha(q)==item['artifact_sha256'],q
        dest=A/Path(*module.split('.')).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
        dest.symlink_to(q)
        files[str(q)]=sha(q)
        for suffix in ['.olean.private','.olean.server','.ilean','.ir']:
            source=q.with_suffix(suffix);target=dest.with_suffix(suffix)
            row={'path':str(source),'exists':source.exists()}
            if source.exists():
                row['sha256']=sha(source);files[str(source)]=row['sha256'];target.symlink_to(source)
            sidecars.append(row)
    # Bind the union of audited external imports, not every file visible on LEAN_PATH.
    external_paths=[]; external_artifacts={}
    for context in m['contexts'].values():
        p=Path(context['inputs']);assert sha(p)==context['inputs_sha256'];files[str(p)]=sha(p)
        inp=json.loads(p.read_text()); roots=[Path(s) for s in inp['LEAN_PATH'].split(':') if s]+[L/'lib/lean']
        for root in roots:
            if '/.lake/packages/' in str(root) and root not in external_paths: external_paths.append(root)
        for name in json.loads((p.parent/'imported-modules.json').read_text()):
            if name.startswith(('Native','Concise','Drk')):continue
            rel=Path(*name.split('.')).with_suffix('.olean')
            artifact=next(root/rel for root in roots if (root/rel).is_file())
            h=sha(artifact);assert inp['files'][str(artifact)]==h,(p,name)
            if name in external_artifacts:assert external_artifacts[name]['sha256']==h,name
            else:
                external_artifacts[name]={'path':str(artifact),'sha256':h};files[str(artifact)]=h
                for suffix in ['.olean.private','.olean.server','.ilean','.ir']:
                    q=artifact.with_suffix(suffix);row={'path':str(q),'exists':q.exists()}
                    if q.exists():row['sha256']=sha(q);files[str(q)]=row['sha256']
                    sidecars.append(row)
    lp=':'.join(map(str,[O,A]+external_paths+[L/'lib/lean']))
    (B/'LEAN_PATH').write_text(lp+'\n')
    for p in (D/'candidate').rglob('*'):
        if p.is_file():files[str(p)]=sha(p)
    save(B/'inputs.json',{'files':files,'external_artifacts':external_artifacts,'sidecars':sidecars,'LEAN_PATH':lp,
        'scope':'Compile two import umbrellas and Lake configuration only; all mathematical module artifacts are reused read-only.'})
    steps=[]
    jobs=[('NativeJointRaw',D/'candidate/Joint/NativeJointRaw.lean',D/'candidate/Joint'),
          ('NativeJoint',D/'candidate/Joint/NativeJoint.lean',D/'candidate/Joint'),
          ('lakefile',D/'candidate/lakefile.lean',D/'candidate')]
    for name,source,root in jobs:
        output=O/(name+'.olean');cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-R',str(root),'-o',str(output),str(source)]
        start=time.monotonic()
        with (B/(name+'.log')).open('x') as log:
            proc=subprocess.run(cmd,cwd=D/'candidate',env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
        step={'name':name,'command':cmd,'seconds':time.monotonic()-start,'exit_code':proc.returncode,
              'source_sha256':sha(source),'log_sha256':sha(B/(name+'.log'))}
        if proc.returncode==0:step['artifact_sha256']=sha(output)
        steps.append(step);save(B/'steps.json',steps)
        print(json.dumps(step),flush=True)
        if proc.returncode:break
    unchanged=all(sha(p)==h for p,h in files.items())
    sidecars_unchanged=all(Path(s['path']).exists()==s['exists'] and (not s['exists'] or sha(s['path'])==s['sha256']) for s in sidecars)
    baseline=json.loads((D/'main-preservation.json').read_text())['files']
    main_unchanged=all(sha(p)==h for p,h in baseline.items())
    result={'status':'passed' if len(steps)==3 and all(s['exit_code']==0 for s in steps) and unchanged and sidecars_unchanged and main_unchanged else 'failed',
            'inputs_sha256':sha(B/'inputs.json'),'steps_sha256':sha(B/'steps.json'),
            'bound_files_unchanged':unchanged,'sidecars_unchanged':sidecars_unchanged,'main_unchanged':main_unchanged,
            'recompiled_mathematical_modules':0,'compiled_umbrellas':2,'Lake_config_checked':len(steps)==3 and steps[-1]['exit_code']==0,
            'limitation':'This proves merged import compatibility against bound existing artifacts, not a fresh-source mathematical rebuild.'}
    save(B/'result.json',result);print(json.dumps(result),flush=True)
    assert result['status']=='passed'

if __name__=='__main__':main()
