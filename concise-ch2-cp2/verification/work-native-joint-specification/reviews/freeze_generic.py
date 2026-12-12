"""Freeze the fixed11 generic layer, separate from ordinary geometry and later extensions."""
from pathlib import Path
import hashlib,json,shutil,sys
J=Path(__file__).resolve().parent.parent;R=J.parents[1];A=J/'generic-audit-v2';D=J/'generic-checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
peer=Path(sys.argv[1]);review=read(peer);assert review['status'].startswith('passed') and review.get('unresolved',[])==[]
assert read(A/'result.json')['status']=='passed' and read(A/'result.json')['exit_code']==0
assert read(A/'summary.json')['status']=='passed'
prep=read(A/'preparation.json');assert len(prep['modules'])==11
for rel,row in prep['source_origins'].items():assert sha(A/rel)==sha(Path(row['path']))==row['sha256']
for cohort,home in [(J/'elaboration/generic-source-cohort.json',J/'elaboration'),(J/'logic/source-cohort.json',J/'logic')]:
 for name,row in read(cohort)['modules'].items():
  assert sha(A/'imports'/(name+'.lean'))==row['source_sha256']==sha(home/(name+'.lean'))
  assert sha(A/'imports'/(name+'.olean'))==row['artifact_sha256']==sha(home/(name+'.olean'))
D.mkdir();origins={}
def copy(p,rel):
 q=D/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(q)==sha(p);origins[str(rel)]={'path':str(p),'sha256':sha(p)}
for p in sorted(A.rglob('*')):
 if p.is_file():copy(p,Path('audit')/p.relative_to(A))
for p in sorted((J/'generic-audit').rglob('*')):
 if p.is_file():copy(p,Path('historical-unbounded-expression-attempt')/p.relative_to(J/'generic-audit'))
for p,rel in [
 (J/'elaboration/generic-source-cohort.json','source-cohorts/elaboration4.json'),
 (J/'logic/source-cohort.json','source-cohorts/logic6.json'),
 (J/'codec-dependencies/manifest.json','source-cohorts/codec-prerequisites.json'),
 (J/'reviews/generic-codec-countermodel-source-review.json','reviews/codec-countermodel-independent-review.json'),
 (J/'reviews/review_generic_boundary.py','reviews/review_generic_boundary.py'),
 (J/'reviews/prepare_generic_audit.py','reviews/prepare_generic_audit.py'),
 (R/'verification/work-native-expansion-integration/mapping/next-joint-logic-review/source-scope-review.json','reviews/logical-source-independent-review.json'),
 (peer,'reviews/auditor-policy-independent-review.json'),
 (Path(__file__),'freeze_generic.py')]:copy(p,Path(rel))
s=read(A/'summary.json');s['package_scope']='Exactly fixed11 generic modules: elaboration4,logic6 andBoolean countermodel1. Raw syntax3 andcodec5 are copied bound prerequisites, not counted as new owners. NativeJointComputationRules and all ordinary Mathlib joint semantic bridges remain outside.';s['historical_failure_preserved']='First collector exited-9 during unbounded raw Expr serialization before AX query output. Its unchanged pins and complete failed attempt are preserved. Final collector uses bounded structural fingerprints and makes no raw expression preservation claim.';s['source_artifacts_included']=True;s['main_written']=False;s['original_written']=False
(D/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
files={str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file() and p!=D/'manifest.json'}
m={'status':'frozen-private-generic-joint-logic-checkpoint','files':files,'source_origins':origins,'scope':s['package_scope'],'new_module_count':11,'fresh_owned_count':1174,'all_source_artifacts_included':True,'mathlib_imports':False,'blanket_empty_axiom_claim':False,'main_written':False,'original_written':False}
(D/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for p in D.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'manifest':str(D/'manifest.json'),'sha256':sha(D/'manifest.json'),'files':len(files),'summary_sha256':sha(D/'summary.json')},indent=2))
