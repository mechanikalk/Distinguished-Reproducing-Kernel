#!/usr/bin/env python3
"""Emit a concrete fresh-project-source build plan without running it."""
import hashlib,json
from pathlib import Path

D=Path(__file__).resolve().parent
R=D.parent.parent
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
m=json.loads((D/'import-manifest.json').read_text())
compat=json.loads((D/'compatibility/result.json').read_text())
steps=json.loads((D/'compatibility/steps.json').read_text())
config=json.loads((D/'lake-config-2/result.json').read_text())
assert all(s['exit_code']==0 for s in steps[:2])
assert config['status']=='passed' and config['all_bound_files_unchanged']
assert all(compat[k] for k in ['bound_files_unchanged','sidecars_unchanged','main_unchanged'])
for rel,h in m['candidate_files'].items():assert sha(D/'candidate'/rel)==h
original_sources=json.loads((D/'main-preservation.json').read_text())['files']
assert all(sha(p)==h for p,h in original_sources.items())
source_snapshot=json.loads((D/'source-snapshot-binding.json').read_text())
assert sha(source_snapshot['snapshot'])==source_snapshot['snapshot_sha256']
external=json.loads((D/'compatibility/inputs.json').read_text())['external_artifacts']
external_roots=[]
for entry in external.values():
    p=Path(entry['path']);marker='/.lake/build/lib/lean/'
    if '/.lake/packages/' in str(p):
        root=str(p).split(marker,1)[0]+marker[:-1]
        if root not in external_roots:external_roots.append(root)
external_roots.append(str(L/'lib/lean'))
output=D/'source-build/artifacts'
lean_path=':'.join([str(output)]+external_roots)
modules=[]
for name in m['topological_order']+['NativeJointRaw','NativeJoint']:
    if name in m['modules']:
        row=m['modules'][name];source=D/'candidate'/row['candidate_source'];deps=row['imports']
    else:
        source=D/'candidate/Joint'/(name+'.lean')
        deps=[line.split()[1] for line in source.read_text().splitlines() if line.startswith('import ')]
    root=D/'candidate/Joint' if name.startswith('Native') else D/'candidate'
    artifact=output/Path(*name.split('.')).with_suffix('.olean')
    modules.append({'module':name,'source':str(source),'source_sha256':sha(source),
        'package_root':str(root),'artifact':str(artifact),'imports':deps,
        'project_dependencies':[n for n in deps if n in m['modules'] or n=='NativeJointRaw'],
        'external_dependencies':[n for n in deps if n not in m['modules'] and n!='NativeJointRaw'],
        'command':[str(L/'bin/lean'),'-DwarningAsError=true','-R',str(root),'-o',str(artifact),str(source)]})
plan={'status':'prepared-not-executed','scope':'Fresh rebuild of 228 project modules plus two umbrellas; external toolchain and Mathlib package artifacts reused read-only.',
    'source_manifest':str(D/'import-manifest.json'),'source_manifest_sha256':sha(D/'import-manifest.json'),
    'source_snapshot_binding_sha256':sha(D/'source-snapshot-binding.json'),
    'compatibility_inputs_sha256':sha(D/'compatibility/inputs.json'),
    'compiler':str(L/'bin/lean'),'compiler_sha256':sha(L/'bin/lean'),
    'working_directory':str(D/'candidate'),'LEAN_PATH':lean_path,
    'external_artifact_catalog':external,'modules':modules,
    'raw_project_modules':[n for n in m['raw_import_closure'] if n in m['modules']]+['NativeJointRaw'],
    'execution_requirements':[
      'Root reviews this isolated candidate before executing a full build or applying main changes.',
      'Create candidate-owned artifact and per-attempt log directories; do not place external or prior project artifact folders on LEAN_PATH.',
      'Verify all candidate source hashes and compatibility external artifact/sidecar hashes before and after the run.',
      'Execute the ordered module commands; stop on the first failure and preserve its source, command, log and partial artifacts.',
      'Resume only successful exact-source/exact-dependency artifacts; changed inputs require a new attempt.',
      'Import-check both umbrellas against only the fresh project outputs and pinned external packages.',
      'Record successful fresh-source results before claiming source-to-artifact correspondence for this candidate.'
    ],
    'future_Lake_build':{'directory':str(D/'candidate'),'setup':'Populate this candidate own .lake/packages using the copied lockfile; never symlink writable main package/cache directories.',
        'full_command':'lake --rehash --wfail build NativeJoint','raw_module_command':'lake --rehash --wfail build +NativeJointRaw',
        'status':'Not executed; package dependencies have not been cloned into the candidate.'},
    'main_application':{'status':'not-applied','new_sources':'Copy 119 unchanged flat sources and two umbrellas into main Joint only after review.',
        'lake_change':'Append the NativeJoint lean_lib declaration from candidate lakefile; preserve existing package, Drk, Concise, CheckSuite.',
        'existing_sources':'All 23 Concise and 86 Drk dependency sources already match main; no replacements required.',
        'checker':'Do not alter exact166 Concise checker contract. NativeJoint requires a separate reviewed module/axiom/dependency audit contract.'}}
save(D/'build-plan.json',plan)
summary={'status':'isolated-source-candidate-and-import-compatibility-complete-fresh-build-pending',
    'project_modules':len(m['modules']),'flat_native_modules':119,'Concise_dependencies':23,'Drk_dependencies':86,
    'new_umbrellas':['NativeJointRaw','NativeJoint'],'raw_external_direct_imports':['Init'],
    'copied_source_bytes':sum(p.stat().st_size for p in (D/'candidate').rglob('*.lean')),
    'verified_frozen_packages':len(m['packages']),'verified_frozen_files':sum(p['verified_files'] for p in m['packages']),
    'source_conflicts':[],'artifact_conflicts':[],
    'umbrella_strict_checks':[{k:s[k] for k in ['name','seconds','source_sha256','artifact_sha256']} for s in steps[:2]],
    'Lake_configuration_retry':config,
    'preserved_failures':['prepare-attempt-1.log: source-list delimiter parsing, before candidate creation',
        'prepare-attempt-2.log: detected absent source pin for copied Drk dependency, before candidate creation',
        'compatibility/lakefile.log: plain Lean did not initialize Lake DSL; unchanged configuration passed with libLake_shared plugin'],
    'foundation_scope':'Raw checker acceptance claims remain those of frozen packages. Raw umbrella also exposes quotient algebra and does not assert every imported theorem has an empty axiom closure. Full meanings and membership retain their explicit interpretation/source assumptions and standard Lean axioms.',
    'excluded_incoming_packages':['member-scalar-bridge','operator-field-analysis'],
    'main166_unchanged':True,'main_Lake_config_unchanged':True,'original_written':False,
    'fresh_project_source_build':'not executed','new_proof_audit':'not executed',
    'evidence':{str(p.relative_to(D)):sha(p) for p in [D/'import-manifest.json',D/'main-preservation.json',D/'source-snapshot-binding.json',
        D/'compatibility/inputs.json',D/'compatibility/steps.json',D/'compatibility/result.json',D/'lake-config-2/inputs.json',
        D/'lake-config-2/result.json',D/'build-plan.json']}}
save(D/'summary.json',summary)
print(json.dumps({'summary_sha256':sha(D/'summary.json'),'build_plan_sha256':sha(D/'build-plan.json'),'fresh_build_stages':len(modules)},indent=2))
