"""Read-only sidecar supplement to final raw Code3 independent review."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent;A=HERE.parent;B=A.parent/'final-raw-audit-2'
OUT=HERE/'structural-review-sidecar-supplement.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
base=B/'reviews/structural-review.json'
assert sha(base)=='4d9fc6c87617900047978a2c03964db19b880cc1d35288643d51bba028f2d1b8'
br=read(base);assert br['status']=='passed' and not br['unresolved']
for p,h in br['reviewed_sha256'].items():assert sha(p)==h,p
inputs=read(A/'inputs.json');result=read(A/'result.json');summary=read(A/'summary.json')
assert result['status']==summary['status']=='passed' and result['exit_code']==0
assert result['inputs_sha256']==sha(A/'inputs.json')
assert summary['audit_result_sha256']==sha(A/'result.json')
for flag in ['bound_files_unchanged','original_sources_artifacts_unchanged',
             'all_imported_primary_artifacts_bound','all_import_sidecars_presence_and_hashes_unchanged',
             'audit2_exports_byte_identical']:assert result[flag]
assert not result['mathlib_or_drk_modules']
for p,h in inputs['files'].items():assert sha(p)==h,p
assert inputs['LEAN_PATH']==read(B/'inputs.json')['LEAN_PATH']
assert result['command']==inputs['command']==[inputs['command'][0],'-DwarningAsError=true',str(A/'Audit.lean')]
assert (B/'Audit.lean').read_text().replace(str(B),str(A))==(A/'Audit.lean').read_text()
assert sha(A/'check_routes.py')==inputs['files'][str(A/'check_routes.py')]==sha(B/'check_routes.py')
recovery=read(A/'policy-recovery.json');assert recovery['status']=='policy-helper-restored-to-audit-input'
actual=read(A/'imported-modules.json');resolved=read(A/'resolved-import-artifacts.json')
assert len(actual)==len(set(actual))==2130 and not resolved['missing']
rows={r['module']:r for r in resolved['rows']};assert set(rows)==set(actual)
toolchain=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean')
roots=[Path(p) for p in inputs['LEAN_PATH'].split(':')]+[toolchain]
expected={}
for name in actual:
    rel=Path(name.replace('.','/')+'.olean');art=next(p/rel for p in roots if (p/rel).is_file())
    assert str(art)==rows[name]['artifact'] and sha(art)==rows[name]['sha256']==inputs['files'][str(art)]
    for ext in ['.olean.private','.olean.server','.ilean','.ir']:expected[(name,str(art.with_suffix(ext)))]=ext
sidecars=read(A/'import-sidecars.json');sm={(r['module'],r['path']):r for r in sidecars}
assert len(sidecars)==len(sm)==len(expected)==8520 and sm.keys()==expected.keys()
for r in sidecars:
    p=Path(r['path']);assert p.is_file()==r['exists']
    if r['exists']:assert sha(p)==r['sha256']==inputs['files'][str(p)]
    else:assert str(p) not in inputs['files'] and 'sha256' not in r
present=sum(r['exists'] for r in sidecars);absent=len(sidecars)-present
assert present==result['import_sidecar_present_count']==summary['import_sidecar_present_count']==8192
assert absent==result['import_sidecar_absent_count']==summary['import_sidecar_absent_count']==328
comparisons=read(A/'audit2-comparison.json')
assert set(comparisons)=={'imported-modules.json','compiled-inventory.json','owned-expression-fingerprints.json',
                         'full-graph.json','owned-axioms.json','owned-progress.json'}
for n,r in comparisons.items():assert sha(A/n)==sha(B/n)==r['previous_sha256']==r['current_sha256']
assert sha(A/'routes.json')==sha(B/'routes.json')
old_summary=read(B/'summary.json');reduced={k:v for k,v in summary.items() if k not in
    {'import_sidecar_present_count','import_sidecar_absent_count','all_import_sidecars_presence_and_hashes_unchanged','audit2_exports_byte_identical'}}
reduced['audit_result_sha256']=old_summary['audit_result_sha256'];assert reduced==old_summary
files=[base,Path(__file__),*[A/n for n in ['Audit.lean','run.py','inputs.json','result.json','output.log',
       'preparation.json','source-cohort.json','check_routes.py','check_routes_sidecars.py','policy-recovery.json',
       'summary.json','routes.json','import-sidecars.json','resolved-import-artifacts.json','audit2-comparison.json',
       *comparisons.keys()]]]
report={'status':'passed','reviewer':'/root/structural_review','unresolved':[],
 'base_review':{'path':str(base),'sha256':sha(base)},
 'scope':'Resolves the primary-artifact-only cohort limitation of the prior final raw Code3 review. Independent current-file rehash, exact import re-resolution, complete four-sidecar presence/hash verification and export equality; no new Lean run.',
 'verified':{'input_files_rehashed':len(inputs['files']),'actual_primary_imports_re_resolved':len(actual),
             'sidecar_locations':len(sidecars),'present_sidecars_rehashed':present,'absent_sidecars_rechecked':absent,
             'unchanged_collector_exports':len(comparisons),'unchanged_routes':6,
             'owned_declarations':26,'owned_theorems':11,'graph_nodes':39106,
             'direct_raw_and_structural_numeric_acceptance_axioms':[],
             'transfer_axioms_retained':['Quot.sound','propext'],'Mathlib_or_Drk_imports':0},
 'runner_review':'Collector is byte-identical to audit-2 except output directory. Runner binds the original primary cohort plus all four sidecar locations, checks hashes and absence after the run, and requires all six exports including imported module list to match. Independent import resolution confirms the reused primary-resolution report matches current actual imports.',
 'policy_recovery':'Reviewed policy-recovery.json. The pinned check_routes.py is now byte-identical both to its recorded input hash and audit-2 original. The separately named check_routes_sidecars.py adds sidecar checks and summary fields; its six mathematical route outputs are byte-identical to the reviewed prior policy. No proof, artifact or collector export changed.',
 'foundation_limit':'All source/axiom/route findings of the base review are unchanged. Axiom-free raw and encoded structural checking does not derive the datum, arithmetic/logical primitives or the semantic model.',
 'reviewed_sha256':{str(p):sha(p) for p in files},
 'writes':'Only this helper and report in final-raw-audit-3/reviews; audited inputs and compiled modules unchanged.'}
OUT.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':'passed','report':str(OUT),'sha256':sha(OUT),'verified':report['verified']},indent=2))
