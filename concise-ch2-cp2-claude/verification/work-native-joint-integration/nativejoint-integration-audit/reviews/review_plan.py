from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,re
A=Path(__file__).resolve().parent.parent;I=A.parent;R=I.parents[1]
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=['plan.json','provenance-catalog.json','preparation-inputs.json','Audit.lean','Probe.lean','prepare.py','common.py','run.py','verify.py','README.md']
reviewed={str(A/n):sha(A/n) for n in files}
for n in ['prepare.py','common.py','run.py','verify.py']:ast.parse((A/n).read_text(),filename=str(A/n))
p=read(A/'plan.json');assert p['status']=='prepared-not-executed' and p['owned_module_count']==121
modules=p['owned_modules'];assert len(modules)==len(set(modules))==121
app=read(Path(p['application_plan']));manifest=read(Path(p['source_manifest']))
assert sha(Path(p['application_plan']))==p['application_plan_sha256'];assert sha(Path(p['source_manifest']))==p['source_manifest_sha256']
assert set(modules)=={r['module'] for r in app['install_sources']}
assert all(r['target']==str(R/'Joint'/(r['module']+'.lean')) for r in app['install_sources'])
assert p['target_root']==str(R) and p['project_artifact_root']==str(R/'.lake/build/lib/lean')
assert p['raw_project_modules']==manifest['raw_import_closure'] and len(p['raw_project_modules'])==99
assert p['collector_timeout_seconds']==1200 and p['probe_timeout_seconds']==120
assert sha(Path(p['compiler']))==p['compiler_sha256']
pins=read(A/'preparation-inputs.json')
for path,h in pins['files'].items():assert sha(Path(path))==h,path
collector=(A/'Audit.lean').read_text();probe=(A/'Probe.lean').read_text()
assert re.findall(r'^import (\S+)$',collector,re.M)==modules+['Lean']
assert re.findall(r'^import (\S+)$',probe,re.M)==modules+['Lean']
owned_array=re.search(r'if #\[(.*?)\]\.contains env.header.moduleNames\[idx\]!',collector,re.S).group(1)
planned_array=re.search(r'let planned : Array Name := #\[(.*?)\]',collector,re.S).group(1)
for arr in [owned_array,planned_array]:assert re.findall(r'`([A-Za-z0-9_]+)',arr)==modules
assert 'rows.size % 512 == 0 || rows.size == names.size' in collector
assert 'let axes := (← collectAxioms n).qsort Name.lt' in collector and 'unless axes == cached' in collector
template=Path(pins['collector_template']);assert sha(template)==pins['collector_template_sha256']
def algorithm(s):return s[s.index('structure Node where'):s.index('\n\nend NativeJoint')]
assert algorithm(collector)==algorithm(template.read_text())
catalog=read(A/'provenance-catalog.json');assert len(catalog['packages'])==12
assert len({v['manifest'] for v in catalog['packages']})==11
assert set(catalog['sources'])==set(modules)
for n,row in catalog['sources'].items():
 if row.get('new_import_only_umbrella'):assert n in {'NativeJoint','NativeJointRaw'}
 else:assert sha(Path(row['frozen_source']))==row['source_sha256']
labels={v['label'] for v in catalog['packages']};assert {'scalar-reconstruction','scalar-reconstruction-initial'}<=labels
baseline_rows=0
for entry in catalog['packages']:
 mf=Path(entry['manifest']);assert sha(mf)==entry['manifest_sha256'];md=read(mf)
 for name,row in entry['files'].items():
  f=Path(row['path']);assert sha(f)==row['sha256']==md['files'][str(f.relative_to(mf.parent))]
 baseline_rows+=read(Path(entry['files']['owned-axioms.json']['path']))['owned_count']
common=(A/'common.py').read_text();runner=(A/'run.py').read_text();verifier=(A/'verify.py').read_text()
assert "build_inputs=read(ip);rehash(build_inputs['files']);pins.update(build_inputs['files'])" in common
assert "p.resolve().is_relative_to(root)" in common
assert "{'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}" in runner
assert runner.index('verify_receipts(plan,app,a.receipt)')<runner.index('probe=subprocess.run')<runner.index("str(A/'Audit.lean')",runner.index('probe=subprocess.run'))
assert 'verify_receipt_conditions(receipt_conditions)' in runner
assert 'verify_receipt_conditions' in verifier
for f in [Path(p['application_plan']),Path(p['source_manifest']),template,I/'main-application/apply.py',I/'main-application/run_main_lake.py',Path(__file__)]:reviewed[str(f)]=sha(f)
report={'status':'independent-audit-plan-review-passed','reviewer':'foundation_status','time_utc':datetime.now(timezone.utc).isoformat(),'unresolved':[],'reviewed_files':reviewed,
 'checks':{'owned_modules':121,'import_only_umbrellas':2,'raw_project_modules_before_umbrella':99,'frozen_packages':11,'selected_frozen_audit_baselines':12,'preparation_pins_rehashed':len(pins['files']),'frozen_owner_rows_across_baselines_including_overlap':baseline_rows,'Python_sources_parsed':4,'Lean_probe_or_collector_executed':False,'main_build_or_install_executed':False},
 'findings':['Ownership is exactly all121 installed modules, including generated helpers; both import-only umbrellas are explicitly allowed and verified to have zero owners.','Successful reviewed installation, exact230-stage fresh-source gate and actual main Lake build receipt are required before any Lean probe. Main build input pins and recorded sidecar conditions are revalidated and carried into the audit.','Search paths are restricted to actual main Lake, copied external package and exact toolchain roots; inherited Lean path/source/sysroot variables are cleared. Project source/primary/present sidecar symlink escapes are rejected.','Every actual imported primary, available source and four sidecar locations is bound before collection and rechecked afterward. Project modules resolve only in the main build tree, including pre-probe shadow checks.','Collector preserves the reviewed complete type/body/inductive traversal and builtin/memo axiom comparison for every owner, with batched512 progress. Independent verifier reproduces complete closure axioms and raw Mathlib/Drk exclusion.','All12 available selected frozen baselines across11 packages are compared, including both scalar audits. Reachable graph rows, existing complete module inventories, expression fingerprints, axioms and historical supplier route predicates are checked; unavailable earlier fingerprints are reported as gaps.','Receipt schema was checked against the actual current apply.py and run_main_lake.py writers. No mutation or retry action is hidden in the audit runner.'],
 'scope_limits':['Plan/runner approval only: actual main build, imports, collector results and proof provenance remain to be checked after receipt gates pass.','The audit covers the initial121-module library cohort, not the later halving/foundation packages or the old separate Concise166 audit contract.','Raw source closure is Init-only outside project sources but quotient theorems may retain measured axioms; semantic interpretations and original source admission/history contexts remain explicit.','No foundational discharge, scalar-field completion or whole-datum uniqueness is claimed.'],
 'review_revisions_resolved':['Added frozen original-four scalar audit in addition to reflection audit.','Rehash and carry main-build receipt input pins and recorded sidecar conditions.','Reject physical project source/primary/sidecar paths escaping their permitted main-copy trees.']}
out=A/'reviews/foundation-status-plan-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(out),'sha256':sha(out),'plan_sha256':sha(A/'plan.json'),'checks':report['checks']}))
