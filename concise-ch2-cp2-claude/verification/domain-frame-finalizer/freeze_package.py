"""Freeze prepared private metadata helpers after independent static review only."""
from pathlib import Path
import ast,datetime,hashlib,json,sys
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
review_path=Path(sys.argv[1])
review=review_path.read_text()
helpers=['checkpoint_common.py','checkpoint-inputs.json','finalize_checkpoint.py','check_final_freshness.py','documentation.py']
for f in helpers:
 assert sha(D/f) in review,('independent review does not pin current helper',f)
for p in D.glob('*.py'):ast.parse(p.read_text())
static=json.loads((D/'static-documentation-review.json').read_text())
assert static['status']=='static-sequential-anchors-passed' and len(static['files'])==5
assert static['documentation_helper_sha256']==sha(D/'documentation.py')
(D/'independent-static-review.json').write_bytes(review_path.read_bytes())
files=[*helpers,'prepare_inputs.py','prepare_helpers.py','static_documentation_check.py','static-documentation-review.json','freeze_package.py','independent-static-review.json','independent-audit-review.json']
files += [str(p.relative_to(D)) for p in sorted((D/'documentation-preview').rglob('*')) if p.is_file()]
audit_review=D/'independent-audit-review.json'
assert sha(audit_review)=='aceaec2f62b8316725e5a505456c1e28284406af7110b4e1e270b17f5a31827b'
for f in helpers: assert sha(D/f) in audit_review.read_text()
m={'status':'prepared-static-reviewed-frozen-never-executed','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'main_execution':'No finalizer/freshness/default/apply execution; only AST syntax parsing and AST-only sequential documentation replacement simulation. All previews contain explicit fresh-count placeholders.','baseline_main_report_sha256':'a61b6900baf75190925ec111ba17ee54a5545576c8c78ad3e30616f9a92dafbf','required_new_main_sources':102,'expected_after_root_mapping':{'whole_assertions':32,'component_records':133,'correction_records':3},'expected_after_finalization':{'stages':80,'integrated':80,'pending':0,'linked_manifests':33},'guard_scope':['Exact current sources/checker/independent core/original1830/copied461','All prior soundness/inverse/witness/checker/membership gates','Exact CC10 types and9other bodies from pinned immutable candidate evidence; only finite-child proof AX reduction','SM18 and RadialLog26 exact previous ownership/axiom contracts unchanged','Exact Frame22/Log24/Kernel6 owner contracts, including foreign normalizedOverlap.eq_1','122certificate/198construction/26numeric/17structural/15domain-frame routes','Fresh source-ledger audit after only two non-log components and separate domain clarification; whole row open'], 'historical_policy':'All old30 manifest fields preserve their original meanings and bytes except refreshed main_integration_audit and append-only historical_main_integration_audits; new pre_domain_frame_manifest and domain_frame_checkpoint record current closure and only the changed CC proof successor. Earlier proof_successor/dependency_refresh/checkpoint fields are never overwritten.','ordered_root_steps':['Fresh full main audit passes','Guarded kernel component/domain mapping','Existing metadata-only source-evidence refresh','Source-ledger checker','Finalizer default review then --apply','Freshness default review then --apply','Independent final-state review'], 'outputs':['verification/integration-domain-frame-reconciliation.json','verification/integration-domain-frame-final-freshness.json'],'independent_review_source':str(review_path),'independent_review_sha256':sha(review_path),'artifacts':{str((D/f).resolve()):sha(D/f) for f in files}}
p=D/'manifest.json';p.write_text(json.dumps(m,indent=2)+'\n');print('FROZEN prepared package',sha(p))
