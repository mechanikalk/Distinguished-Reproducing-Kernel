from pathlib import Path
import hashlib,json,ast
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';B=R/'verification/native-finite-expansion-baseline';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
expected='0e764fd0760743d0a9078014dcd858c8b612fa2166a5eb9182d14a12845fcc83';assert sha(T/'application-inputs.json')==expected
pins=read(T/'application-inputs.json');prepared=read(T/'application-prepared.json');assert pins['ready'] and pins['pending']==[]
assert prepared['status']=='prepared-dry-run' and prepared['application_inputs_sha256']==expected and prepared['application_script_sha256']==sha(T/'apply_candidate.py')
assert sha(B/'manifest.json')==pins['baseline_manifest_sha256'];base=read(B/'manifest.json');assert len(base['files'])==len(base['source_origins'])==476
for rel,h in base['files'].items():assert sha(B/rel)==h and sha(R/base['source_origins'][rel])==h,rel
for rel,h in pins['evidence'].items():
 p=R/rel;assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink() and sha(p)==h,rel
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert len(current)==155 and current==base['source_sha256']==prepared['before_sources']
cohortpath=R/pins['source_cohort']['path'];assert sha(cohortpath)==pins['source_cohort']['sha256'];cohort=read(cohortpath);assert len(cohort['sources'])==166 and pins['sources']==cohort['new_source_records']
changes={};stages=read(R/'verification/staged-drafts.json');assert len(stages)==141
names=['NativeAdjointKernelCore','NativeAdjointKernelMeaning','NativeFiniteSumCore','NativeFiniteSumSemantics','NativeFiniteSumCodecs','NativeExpansionCore','NativeExpansionMeaning','NativeFiniteSumInterpretation','NativeFiniteSumMembership','NativeExpansionMembership','NativeSpecificationAssembly'];assert [r['module'] for r in pins['sources']]==['Concise.'+n for n in names]
for x in pins['sources']:
 target=R/x['target'];stage=R/x['stage'];source=R/x['source'];assert target.parent==R/'Concise' and stage==R/'staging'/(target.stem+'Draft.lean') and not target.exists() and not stage.exists();assert sha(source)==x['sha256']==cohort['sources'][x['target']]
 changes[x['target']]=sha(source);changes[x['stage']]=sha(source)
 stages.append({'path':x['stage'],'sha256':x['sha256'],'source_copy':str(source),'status':'checked-staging-only-main-integration-pending','scope':pins['scope'],'verification_manifest':pins['candidate_audit'],'intended_successor':x['target']})
assert len(stages)==152 and stages[:141]==read(R/'verification/staged-drafts.json')
old=(R/'Concise.lean').read_text().splitlines();newpath=R/pins['umbrella_candidate']['path'];new=newpath.read_text().splitlines();at=max(i for i,l in enumerate(old) if l.startswith('import '))+1;assert new==old[:at]+['import Concise.'+n for n in names]+old[at:]
changes['Concise.lean']=sha(newpath)
for k,dest in [('checker_candidate','scripts/check_concise.py'),('foundation_checker_candidate','scripts/check_foundation_core.py')]:
 spec=pins[k];assert sha(R/spec['path'])==spec['sha256'];changes[dest]=spec['sha256']
changes['verification/staged-drafts.json']=hashlib.sha256((json.dumps(stages,indent=2)+'\n').encode()).hexdigest()
top=pins['top_manifest'];assert top['target']=='verification/integration-native-finite-expansion.json' and not (R/top['target']).exists();assert sha(R/top['source'])==top['sha256']=='f4577551de8bddeb130b66569dcb54491fb619201b5e93415222b6ddd6be2a3b';tv=read(R/top['source']);assert tv['ready'] and tv['pending']==[];changes[top['target']]=top['sha256'];assert changes==prepared['changes'] and len(changes)==27
prospective={**current,**{r['target']:r['sha256'] for r in pins['sources']},'Concise.lean':changes['Concise.lean']};assert prospective==cohort['sources']
for check in pins['required_evidence_checks']:
 v=read(R/check['path']);assert all(v[k]==expected for k,expected in check['equals'].items())
# Four wrappers were read in full. Record exact source pins and mechanically
# check the two durable launch wrappers have exclusive markers/logs and fixed
# checker paths; do not invoke either runner or the application script.
helpers={n:sha(T/n) for n in ['prepare_application.py','apply_candidate.py','run_main_audit.py','run_foundation_audit.py']}
for n,checker in [('run_main_audit.py','scripts/check_concise.py'),('run_foundation_audit.py','scripts/check_foundation_core.py')]:
 s=(T/n).read_text();ast.parse(s);assert "(D / 'launch.json').open('x')" in s and "(D / 'stdout.log').open('x')" in s and "process.wait()" in s and "'source_hashes_unchanged': unchanged" in s and "'application_sha256': sha(Q / 'application-result.json')" in s;assert checker in s
record={'status':'passed','unresolved':[],'application_inputs_sha256':expected,'application_script_sha256':helpers['apply_candidate.py'],'changes':changes,'reviewed_helpers':helpers,'prepared_sha256':sha(T/'application-prepared.json'),'reviewed_write_count':27,'baseline_files_and_origins_rehashed':476,'evidence_files_rehashed':len(pins['evidence']),'independent_prospective_source_count':166,'independent_stage_count':152,'checks':['Exact11 source additions and11 matching staging additions; all154 existing nonumbrella proof sources unchanged.','Umbrella is exactly11 ordered import additions; both reviewed checker bytes and one ready top copied exactly.','Complete27 target digests independently reconstructed, including all152 staged records with original141 as an exact prefix.','All476 frozen baseline copies and476 live source origins rehashed; all pinned evidence files rehashed.','Apply defaults to dry run, verifies review exact inputs/script/changes before writes, and restricts paths to the separate concise root. No original, existing proof source, ledger, exporter or cache target.','Main and foundation runners each use exclusive launch/log creation, exact applied-source/checker pins, durable PID/result, and post-run source checks. Their full audits remain future root execution.','Private canonical raw5926 preservation, fresh193 AX, reviewed checker60 routes/193 gates and explicit context/fixed-provider policies are bound; fresh main6119 and isolated28-module AX are not claimed yet.'],'scope':'Independent static review of all four wrappers plus concrete application inputs/dryrun and independent27-write hash reconstruction. No application, build, main audit, foundation audit or wrapper execution was performed by this reviewer. Only this private review file is written.'}
out=T/'application-review.json';assert not out.exists();out.write_text(json.dumps(record,indent=2)+'\n');print(sha(out));print('evidence',record['evidence_files_rehashed'])
