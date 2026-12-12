from pathlib import Path
import hashlib,json,shutil,sys
A=Path(__file__).resolve().parent;J=A.parent;M=J/'membership';Q=J/'membership-checkpoint';read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
peer=Path(sys.argv[1]);expected=sys.argv[2];assert not Q.exists() and sha(peer)==expected
pr=read(peer);assert pr['status'].startswith('passed') and pr.get('unresolved',[])==[]
for k,h in pr.get('reviewed_sha256',pr.get('reviewed_files',{})).items():
 p=Path(k) if Path(k).is_absolute() else J.parents[1]/k
 assert sha(p)==h,p
source_review=J/'elaboration/reviews/generic-native-membership-source-review.json';assert sha(source_review)=='e4ac2cbddecec5040973afa1a12d1988aab20f503431a7de0181accd2787e545'
summary=read(A/'summary.json');assert summary['status']=='passed' and summary['owned_count']==50 and summary['selected_routes']==28
run=read(A/'result.json');assert run['status']=='passed' and run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['all_actual_import_artifacts_bound'];assert run['inputs_sha256']==sha(A/'inputs.json')
for k,h in read(A/'inputs.json')['files'].items():assert sha(Path(k))==h,k
cohort=read(M/'arbitrary-source-cohort.json');assert summary['source_cohort_sha256']==sha(M/'arbitrary-source-cohort.json')
for n,v in cohort['modules'].items():
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:assert sha(M/(n+ext))==v[key]
Q.mkdir();origins={}
def copy(p,rel):
 out=Q/rel;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out);assert sha(out)==sha(p);origins[str(rel)]={'path':str(p),'sha256':sha(p)}
for home,prefix in [(M,Path('membership')),(A,Path('audit'))]:
 for p in sorted(home.rglob('*')):
  if p.is_file() and '__pycache__' not in p.parts:
   rel=p.relative_to(home)
   if 'pending-fixed' in rel.parts:rel=Path('historical-uncompiled-fixed-draft')/p.name
   copy(p,prefix/rel)
copy(peer,Path('reviews/auditor-review.json'));copy(source_review,Path('reviews/source-review.json'))
for p in [J/'joint-proof/NativeJointSpecificationSoundness.lean',J/'joint-proof/NativeJointSpecificationSoundness.olean']:
 copy(p,Path('imported-arbitrary-soundness-boundary')/p.name)
for p in (J/'joint-proof/soundness-build-1').iterdir():
 if p.is_file():copy(p,Path('imported-arbitrary-soundness-boundary/build')/p.name)
for name,home in [('rule-codecs',J/'rule-codecs/checkpoint'),('boolean-codecs',J/'boolean-proof-codecs/checkpoint'),('boolean-checker',J/'boolean-checker/checkpoint')]:copy(home/'manifest.json',Path('upstream-manifests')/(name+'.json'))
summary={**summary,'source_review_sha256':sha(source_review),'auditor_review_sha256':sha(peer),'all_three_actual_sources_artifacts_and_builds_included':True,'historical_failed_inventory_collector_preserved':True,'earlier_generic_only_boundary_record_is_historical':True,'historical_fixed_target_draft_uncompiled_and_outside_audited_cohort':True,'source_soundness_import_snapshot_not_an_additional_owned_audit_claim':True}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');files={str(p.relative_to(Q)):sha(p) for p in Q.rglob('*') if p.is_file()};manifest={'status':'frozen-private-arbitrary-native-joint-membership','files':files,'source_origins':origins,'modules':3,'owned_count':50,'selected_routes':28,'fixed_joint_acceptance_claimed':False,'main_written':False,'original_written':False,'scope':summary['scope']};(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');assert all(sha(Q/p)==h for p,h in files.items());print(json.dumps({'manifest':str(Q/'manifest.json'),'sha256':sha(Q/'manifest.json'),'files':len(files)}))
