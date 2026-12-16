from pathlib import Path
from copy import deepcopy
import hashlib,json,ast
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-native-geometry';D=Path(__file__).resolve().parent;B=R/'verification/native-geometry-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());digest=lambda b:hashlib.sha256(b).hexdigest()
expected_input='ff8b74fd2ba094ee0f440cc23eb8a592b8a58917aa4eacca4851d03e8ff22d6b';expected_script='bba1632d912bab8875b25a797882d79da99ab31e25cd5d1100f56f6c4e81b3a0'
assert sha(Q/'application-inputs.json')==expected_input and sha(Q/'apply_candidate.py')==expected_script
ast.parse((Q/'apply_candidate.py').read_text())
x=read(Q/'application-inputs.json');p=read(Q/'application-prepared.json');b=read(B/'manifest.json')
assert x['ready'] is True and not x['pending'] and x['goal_status']=='active' and x['fresh_main_and_foundation_audits_required']
assert sha(B/'manifest.json')==x['baseline_manifest_sha256']=='fa5b999bbed09ff81bc3f214a850a5b2581cfd8e8a7ac3440434abcc1a74f0f2'
def safe(rel):
 q=R/rel;assert q.resolve().is_relative_to(R.resolve()) and not q.is_symlink();return q
assert len(b['files'])==355 and b['files'].keys()==b['source_origins'].keys()
for rel,h in b['files'].items():assert sha(B/rel)==sha(safe(b['source_origins'][rel]))==h,rel
assert len(x['evidence'])==593
for rel,h in x['evidence'].items():assert sha(safe(rel))==h,rel
for spec in x['package_manifests']:
 path=safe(spec['path']);assert sha(path)==spec['sha256']
 for rel,h in read(path)['files'].items():
  target=path.parent/rel;assert target.resolve().is_relative_to(path.parent.resolve()) and not target.is_symlink() and sha(target)==h
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert len(current)==119 and current==b['source_sha256']==p['before_sources']
assert sha(R/'verification/concise-audit.json')==x['baseline_main_report_sha256']==b['main_report_sha256']
for target,field in [('scripts/check_concise.py','checker_before_sha256'),('scripts/check_foundation_core.py','foundation_checker_before_sha256'),('Concise.lean','umbrella_before_sha256')]:assert sha(R/target)==x[field]
for check in x['required_evidence_checks']:
 item=read(safe(check['path']))
 for key,v in check['equals'].items():assert item[key]==v
cohort=read(safe(x['source_cohort']['path']));assert sha(safe(x['source_cohort']['path']))==x['source_cohort']['sha256']=='ba1763622e042f639bad3f2383c5a2f1e4c8f8f175c50fec22ff03d94d74f285'
NAMES=['NativeGeometryCore','NativeQuadranceCore','NativeGeometryCodecs','NativeGeometryMeaning','NativeGeometrySemantics','NativeQuadranceMeaning','NativeGeometryPacket','NativeGeometryInterpretation','NativeGeometryMembership','NativeQuadranceMembership','NativeGeometryCarried'];targets={'Concise/'+s+'.lean' for s in NAMES};stage_targets={'staging/'+s+'Draft.lean' for s in NAMES}
assert len(x['sources'])==11 and {r['target'] for r in x['sources']}==targets and {r['stage'] for r in x['sources']}==stage_targets
changes={};stages=deepcopy(read(R/'verification/staged-drafts.json'));assert len(stages)==105 and all('integrated_successor' in r for r in stages)
for r in x['sources']:
 assert r['before_sha256'] is None and not safe(r['target']).exists() and not safe(r['stage']).exists()
 assert sha(safe(r['source']))==r['sha256']==cohort['sources'][r['target']]
 assert r['stage']=='staging/'+Path(r['target']).stem+'Draft.lean'
 changes[r['target']]=changes[r['stage']]=r['sha256']
 stages.append({'path':r['stage'],'sha256':r['sha256'],'source_copy':str(safe(r['source'])),'status':'checked-staging-only-main-integration-pending','scope':x['scope'],'verification_manifest':x['candidate_audit'],'intended_successor':r['target']})
changes['verification/staged-drafts.json']=digest((json.dumps(stages,indent=2)+'\n').encode())
assert len(stages)==116
for key,target in [('umbrella_candidate','Concise.lean'),('checker_candidate','scripts/check_concise.py'),('foundation_checker_candidate','scripts/check_foundation_core.py')]:
 s=x[key];assert sha(safe(s['path']))==s['sha256'];changes[target]=s['sha256']
oldlines=(R/'Concise.lean').read_text().splitlines();newlines=safe(x['umbrella_candidate']['path']).read_text().splitlines();pos=oldlines.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.')
assert newlines==oldlines[:pos]+['import Concise.'+n for n in NAMES]+['']+oldlines[pos:]
t=x['top_manifest'];assert t['target']=='verification/integration-native-geometry.json' and not safe(t['target']).exists() and sha(safe(t['source']))==t['sha256'];changes[t['target']]=t['sha256']
top=read(safe(t['source']));assert top['ready'] and not top['pending'];assert top['source_sha256']=={r['target']:r['sha256'] for r in x['sources']}
assert top['preserved_old_owned_declarations']==4339 and top['preserved_old_local_graph_rows']==10982
assert top['old_mathematical_source_changes']==top['old_proof_body_changes']==[] and top['internal_geometric_formula_schemas']==1
assert set(top['generated_proof_exceptions']['names'])=={'Concise.NativeGeometrySemantics.evalTerm.eq_def','Concise.NativeGeometrySemantics.evalFormula.eq_def'} and not top['generated_proof_exceptions']['raw_or_alpha_body_equivalence_claimed']
review=read(safe(x['checker_review']));assert review['status']=='passed' and not review['unresolved'];assert review['reviewed_checker_sha256']==x['checker_candidate']['sha256'] and review['reviewed_foundation_checker_sha256']==x['foundation_checker_candidate']['sha256']
assert review['old_route_records_replayed']==715 and review['old_functions_restored_exactly'] and review['old_module_ast_restored_exactly']
assert len(changes)==27 and changes==p['changes'];assert p['application_inputs_sha256']==expected_input and p['application_script_sha256']==expected_script
assert p['status']=='prepared-dry-run' and (p['source_count'],p['new_modules'],p['replaced_module_sources'],p['changed_old_proof_bodies'],p['stages'])==(130,11,0,0,116)
prospective={**current,**{r['target']:r['sha256'] for r in x['sources']},'Concise.lean':x['umbrella_candidate']['sha256']};assert prospective==cohort['sources']
expected_targets=targets|stage_targets|{'Concise.lean','scripts/check_concise.py','scripts/check_foundation_core.py','verification/staged-drafts.json','verification/integration-native-geometry.json'};assert set(changes)==expected_targets
result={'status':'passed','unresolved':[],'application_inputs_sha256':expected_input,'application_script_sha256':expected_script,'changes':changes,'reviewed_write_count':27,'evidence_files_rehashed':593,'baseline_files_and_live_origins_rehashed':355,'package_manifests_verified':7,'review_scope':'Independent static review of guarded application and exact read-only reconstruction of all27 prospective target digests. No application or main/original write executed. Existing118 mathematical module sources remain byte-identical; umbrella only gains exact11 ordered imports and separator. Old4339 raw compiled proofs are preserved; exactly2 new generated helpers retain explicit reviewed re-elaboration status. Fresh main130 and isolated foundation14 audits remain required.','reviewer_sha256':sha(Path(__file__)),'application_prepared_sha256':sha(Q/'application-prepared.json'),'checker_review_sha256':sha(safe(x['checker_review'])),'main_files_written':False,'original_files_written':False}
out=Q/'application-review.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':'passed','application_review_sha256':sha(out),'writes':len(changes)}))
