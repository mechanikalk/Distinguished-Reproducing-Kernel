"""Freeze the verified112 checkpoint and separate unpromoted candidate inventories.

Writes only a new kernel-pairing-baseline and this private mapping directory.
No prospective final module/stage/ownership counts are asserted.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D=R/'verification/work-kernel-pairing/mapping';B=R/'verification/kernel-pairing-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
pins={
 'verification/concise-audit.json':'3dc75d4478927736c304b06b256caf1ff4a537375ac85b776a5aeead648cf30b',
 'verification/source-ledger-audit.json':'ffae942f1efbd33f43622bac27f69703fafe40d5e99f646734474a09bc2cd3d5',
 'verification/integration-incidence-validity-reconciliation.json':'3a35faa2f10c6c39866bd0e326941414e20ea96647f3dc178e53fc33fc967255',
 'verification/integration-incidence-validity-final-freshness.json':'3d3c44f4e9934d9bd96dd4494858d7a93e4970e882f612cf1277ba31bfb55daa',
 'verification/work-construction-validity/semantics/final-state-review/final-state-review.json':'85450f836e8d0bb02354d1642d09dd857e2df3264bfa1370fe9cf27634d48a0d',
 'provenance/compact-dual-source-ledger.json':'b9c6be5faf938c184f7ed65c2e44b2d41961f4e501d2586885320bf75a2becba'}
for p,h in pins.items():assert sha(R/p)==h,p
report=read(R/'verification/concise-audit.json');rec=read(R/'verification/integration-incidence-validity-reconciliation.json')
assert report['status']==rec['status']=='passed' and rec['goal_status']=='active'
sources={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(sources)==112 and sources==report['source_sha256']
raw=read(R/'verification/concise-dependencies-raw.json');by={r['name']:r for r in raw};assert len(by)==len(raw)==10913
own=[r for r in raw if r['module']=='Concise' or r['module'].startswith('Concise.')]
assert len(own)==4270 and sum(r['kind']=='theorem' for r in own)==3069 and all(r['axioms_audited'] for r in own)
assert report['theorem_count']==2862 and report['core_theorem_count']==259 and report['core_axiom_union']==[]
assert set(report['axiom_union'])=={'Classical.choice','Quot.sound','propext'} and report['import_report']['zfc_modules']==[]
assert report['audit_script_sha256']==sha(R/'scripts/check_concise.py')
for p,h in report['audit_helpers_sha256'].items():assert sha(R/p)==h
stages=read(R/'verification/staged-drafts.json');assert len(stages)==95
stage_sources={s['path']:s['sha256'] for s in stages};assert len(stage_sources)==95
for row in stages:
 assert sha(R/row['path'])==row['sha256']
 link=row['integrated_successor'];assert link['source_sha256']==sources[link['path']] and link['report_sha256']==pins['verification/concise-audit.json']
links={str(p.relative_to(R)):sha(p) for p in sorted((R/'verification').glob('integration-*.json')) if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
assert len(links)==40
for rel in links:
 link=read(R/rel)['main_integration_audit'];assert link['report_sha256']==pins['verification/concise-audit.json']
 assert all(sources[p]==h for p,h in link['source_sha256'].items())
selected=set(sources)|set(stage_sources)|set(links)|set(pins)|{
 'README.md','docs/foundations-audit.md','docs/concise-obligations.md','docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md',
 'Makefile','lakefile.lean','lake-manifest.json','lean-toolchain',
 'provenance/source-snapshot.json','scripts/check_concise.py','scripts/check_source_ledger.py','scripts/verification/ExportConciseDependencies.lean',
 'verification/concise-audit.log','verification/concise-completeness-type-axioms.json',
 'verification/concise-dependencies-raw.json','verification/concise-dependencies.json','verification/concise-imports.json','verification/concise-memo-axioms.json','verification/concise-signatures.txt',
 'verification/foundation-core-audit.json','verification/foundation-core-audit.log','verification/foundation-core-axioms.json','verification/staged-drafts.json',
 'verification/integration-calibration-bisector-reconciliation.json','verification/integration-calibration-bisector-final-freshness.json',
 'verification/work-construction-validity/semantics/final-state-review/review_final_state.py',
 'verification/work-construction-validity/mapping/independent-review.json','verification/work-construction-validity/mapping/inputs.json',
 'verification/work-construction-validity/application-inputs.json','verification/work-construction-validity/application-result.json','verification/work-construction-validity/application-review.json'}
# Also preserve every explicit audit/foundation entry-point source available now.
selected|={str(p.relative_to(R)) for p in (R/'scripts').glob('*foundation*') if p.is_file()}
observed={p:sha(R/p) for p in sorted(selected)}
for p in observed:assert (R/p).is_file() and not (R/p).is_symlink(),p
assert not B.exists(),'Refusing to overwrite an existing immutable baseline'
B.mkdir(parents=True)
files={};origins={}
def copy(source,target):
 assert source.is_file() and not source.is_symlink(),source
 destination=B/target;assert not destination.exists(),target
 destination.parent.mkdir(parents=True,exist_ok=True);content=source.read_bytes();destination.write_bytes(content)
 h=hashlib.sha256(content).hexdigest();assert sha(source)==h==sha(destination)
 files[str(target)]=h;origins[str(target)]=str(source.relative_to(R))
for rel in observed:copy(R/rel,Path(rel))
private={}
packages={
 'lower_validity':('verification/next-lower-incidence-validity-checkpoint','af3bdca3654dce91c71f93f6b7aa343bfa7d2a8db704c9dcfd4bfd158d7142b1'),
 'pairing_recovery':('verification/next-kernel-pairing-recovery-checkpoint','e880f386780eca8a5e5612834886dcfff801bbc6a849fb3d38bf949cc7108f73')}
for label,(directory,manifest_sha) in packages.items():
 package=R/directory;p=package/'manifest.json';assert sha(p)==manifest_sha
 m=read(p);declared=m['files'];verified={}
 for rel,h in declared.items():
  assert isinstance(h,str) and (package/rel).is_file() and not (package/rel).is_symlink()
  assert sha(package/rel)==h,(label,rel);verified[rel]=h
 prefix=Path('private-candidates')/label;copy(p,prefix/'manifest.json')
 copied_sources={};copied_evidence={}
 for rel,h in sorted(verified.items()):
  if rel.endswith('.lean'):
   target=prefix/rel;copy(package/rel,target);copied_sources[rel]={'sha256':h,'baseline_copy':str(target)}
  elif rel.endswith(('.json','.py','.patch')) or rel=='LEAN_PATH':
   target=prefix/rel;copy(package/rel,target);copied_evidence[rel]={'sha256':h,'baseline_copy':str(target)}
 private[label]={'status':'unpromoted-private-candidate-inventory-only','external_manifest':{'path':str(p.relative_to(R)),'sha256':manifest_sha},
   'frozen_manifest_copy':str(prefix/'manifest.json'),'declared_artifacts_independently_verified':len(verified),
   'source_files':copied_sources,'copied_evidence':copied_evidence,
   'all_declared_file_sha256':verified,'scope':'Separate prior private experiment. Neither its module list nor its staged-source count is adopted as the next integration cohort.'}
# Final checks bind all originals of the copies, including prospective private sources.
for rel,h in observed.items():assert sha(R/rel)==h,rel
for target,origin in origins.items():assert sha(B/target)==sha(R/origin)==files[target]
assert {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}==sources
manifest={'status':'frozen-pre-kernel-pairing-integration-checkpoint','time_utc':datetime.now(timezone.utc).isoformat(),
 'main_report_sha256':pins['verification/concise-audit.json'],'source_sha256':sources,'source_count':112,
 'full_local_reference_graph':{'path':'verification/concise-dependencies-raw.json','sha256':files['verification/concise-dependencies-raw.json'],'declarations':10913},
 'public_theorems':2862,'owned_declarations':4270,'owned_theorems':3069,'core_theorems':259,'core_axiom_union':[],
 'whole_assertions':35,'components':136,'corrections':3,'stages':95,'stage_source_sha256':stage_sources,
 'manifest_current_links':links,'main_linked_manifests':40,
 'final_state_pins':pins,'foundation_report_sha256':files['verification/foundation-core-audit.json'],
 'private_candidate_inventories':private,
 'original_snapshot':report['original_snapshot'],'original_snapshot_classification':report['original_snapshot_classification'],'copied_drk_snapshot':report['copied_drk_snapshot'],
 'source_origins':origins,'files':files,'file_count':len(files),'copied_bytes':sum((B/p).stat().st_size for p in files),
 'prospective_integration':{'ready':False,'module_cohort':None,'stage_count':None,'owned_count':None,'scope':'Freeze verified current state only. Final lower-validity/noncompact-pairing proofs, canonical names, full owned audits, preservation and integration scope remain to be reviewed.'},
 'creation_helper':{'path':str(Path(__file__).relative_to(R)),'sha256':sha(Path(__file__))},
 'goal_status':'active','original_files_written':False,'existing_main_files_written':False}
mp=B/'manifest.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
# The new baseline's bytes are frozen; root only reads or copies from this tree.
for p in B.rglob('*'):
 if p.is_file():p.chmod(0o444)
for p in sorted((p for p in B.rglob('*') if p.is_dir()),key=lambda p:len(p.parts),reverse=True):p.chmod(0o555)
B.chmod(0o555)
result={'status':'passed-new-immutable-baseline','manifest_path':str(mp.relative_to(R)),'manifest_sha256':sha(mp),'files':len(files),
 'sources':112,'full_raw_declarations':10913,'stage_source_files':95,'current_top_manifests':40,
 'copied_bytes':manifest['copied_bytes'],'private_candidate_source_counts':{k:len(v['source_files']) for k,v in private.items()},
 'future_stage_count_unset':True,'all_originals_of_copies_stable':True,'baseline_files_read_only':True,'existing_main_files_written':False,'original_files_written':False}
(D/'baseline-creation-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
