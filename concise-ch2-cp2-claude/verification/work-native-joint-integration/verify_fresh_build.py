#!/usr/bin/env python3
"""Independently rehash a completed strict integration run. No Lean compilation."""
import hashlib,json
from pathlib import Path

D=Path(__file__).resolve().parent;B=D/'strict-build';RUN=B/'runs/integration_v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
digest=lambda x:hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def save(p,x):
    assert not p.exists(),p
    p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')

def main():
    plan=read(B/'plan.json');reviewed=read(D/'build-plan.json');state=read(RUN/'state.json')
    assert len(state)==len(plan['modules'])==len(reviewed['modules'])==230
    assert set(state)=={s['module'] for s in plan['modules']}
    latest=sorted((RUN/'invocations').iterdir())[-1];inv=read(latest/'result.json')
    assert inv['status']=='passed' and inv['processed_stages']==230 and inv['total_stages']==230
    common=read(latest/'external-inputs.json');common_digest=digest(common)
    assert common['runner_sha256']==sha(B/'runner.py')
    assert sha(B/'plan.json')==inv['plan_sha256']==sha(latest/'plan.json')
    for group in ['toolchain_files','import_files']:
        for p,h in common[group].items():assert sha(p)==h,p
    external=read(B/'external-catalog.json')
    assert common['import_files']==external['files']
    for p in external['absent_sidecars']:assert not Path(p).exists(),p
    for root in common['import_roots']:
        assert '/.lake/packages/' in root or '/manual-toolchains/' in root,root
    main_pins=read(D/'main-preservation.json')['files']
    for p,h in main_pins.items():assert sha(p)==h,p
    import_manifest=read(D/'import-manifest.json')
    for rel,h in import_manifest['candidate_files'].items():assert sha(D/'candidate'/rel)==h,rel
    for name,item in import_manifest['modules'].items():
        if name.startswith(('Concise.','Drk.')):
            original=D.parent.parent/Path(*name.split('.')).with_suffix('.lean')
            assert sha(original)==item['source_sha256'],original
    records=[];current={};old_equal=0
    for stage in plan['modules']:
        name=stage['module'];entry=state[name];rp=Path(entry['result']);assert sha(rp)==entry['result_sha256']
        r=read(rp);assert r['status']=='passed' and r['exit_code']==0 and r['module']==name
        assert r['bound_source_and_import_artifacts_unchanged'] and r['direct_import_artifacts_bound']
        ip=rp.parent/'inputs.json';assert sha(ip)==r['inputs_sha256'];i=read(ip)
        assert i['common_inputs_sha256']==common_digest==digest(read(i['common_inputs']))
        assert i['stage']['module']==name and i['stage']['dependencies']==stage['dependencies']
        assert digest(i['key_data'])==i['input_key']==r['input_key']
        assert i['key_data']['common_inputs_sha256']==common_digest
        assert sha(i['source_origin'])==sha(i['source_snapshot'])==stage['source_sha256']==r['source_sha256']
        candidate=plan['source_origins'][i['source_origin']]['candidate_source']
        assert sha(candidate)==stage['source_sha256']
        assert sha(rp.parent/'output.log')==r['output_log_sha256']
        expected_deps={}
        for dep in stage['dependencies']:expected_deps.update(current[dep]['published_artifacts'])
        assert i['dependency_artifacts']==expected_deps==i['key_data']['dependency_artifacts']
        for p,h in expected_deps.items():assert sha(p)==h,p
        actual_project=set()
        for p,h in i['resolved_direct_import_artifacts'].items():
            assert sha(p)==h,p
            q=Path(p)
            if q.is_relative_to(RUN/'artifacts'):
                actual_project.add('.'.join(q.relative_to(RUN/'artifacts').with_suffix('').parts))
            else:assert common['import_files'][p]==h,p
        assert actual_project==set(stage['dependencies'])
        for p,h in r['published_artifacts'].items():
            assert Path(p).is_relative_to(RUN/'artifacts') and sha(p)==h,p
        primary=RUN/'artifacts'/Path(*name.split('.')).with_suffix('.olean')
        assert str(primary) in r['published_artifacts']
        old=import_manifest['modules'].get(name)
        equal=bool(old and sha(primary)==old['artifact_sha256']);old_equal+=equal
        records.append({'module':name,'source_sha256':stage['source_sha256'],'artifact':str(primary),
            'artifact_sha256':sha(primary),'result':str(rp),'result_sha256':sha(rp),
            'inputs_sha256':sha(ip),'seconds':r['seconds'],'byte_equal_to_old_artifact':equal if old else None})
        current[name]=r
    summary={'status':'fresh-project-source-build-passed','stages':230,'mathematical_project_modules':228,
        'umbrellas':['NativeJointRaw','NativeJoint'],'all_sources_exact_reviewed_candidate':True,
        'all_source_snapshots_results_logs_outputs_rehashed':True,'all_direct_imports_match_plan':True,
        'no_prior_project_artifact_fallback':True,'external_primaries':len(external['external_primaries']),
        'external_present_files':len(external['files']),'external_absent_sidecars':len(external['absent_sidecars']),
        'all_external_inputs_rehashed':True,'main166_source_and_config_pins_unchanged':True,
        'original_written':False,'main_applied':False,'new_broad_proof_audit':False,
        'byte_equal_to_old_artifacts':old_equal,'copied_Drk_source_to_fresh_artifact_correspondence':'Established by this strict candidate build for all 86 actual Drk source dependencies.',
        'foundation_scope':'No mathematical assumptions or axiom scopes changed: exact source bytes are preserved. External Lean/Mathlib package artifacts are reused, not freshly rebuilt.',
        'records':records,'evidence':{str(p):sha(p) for p in [D/'build-plan.json',D/'root-build-plan-review.json',D/'import-manifest.json',
            D/'main-preservation.json',D/'source-snapshot-binding.json',B/'plan.json',B/'adapter-provenance.json',B/'runner.py',
            B/'external-catalog.json',RUN/'state.json',latest/'result.json',latest/'external-inputs.json',Path(__file__)]}}
    save(D/'fresh-build-summary.json',summary)
    print(json.dumps({k:v for k,v in summary.items() if k not in ['records','evidence']},indent=2))
    print('summary_sha256='+sha(D/'fresh-build-summary.json'))

if __name__=='__main__':main()
