from pathlib import Path
import hashlib, json, shutil

F=Path(__file__).resolve().parent;J=F.parent;E=J/'elaboration';Q=F/'uniqueness-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
assert not Q.exists()
peer=J.parent/'work-native-expansion-integration/mapping/next-joint-logic-review/uniqueness-audit-independent-review.json'
assert sha(peer)=='b6c66e800a19fc1cd3b15b9f0b219df29afa687b058a4471cb8df5c6a1d96624'
review=read(peer);assert review['status']=='passed' and review['unresolved']==[]
for p,h in review['reviewed_sha256'].items():assert sha(Path(p))==h,p
helpers=[p for p in peer.parent.glob('*.py') if sha(p)==review['review_helper_sha256']]
assert len(helpers)==1
A=F/'uniqueness-audit';summary=read(A/'summary.json');run=read(A/'result.json')
assert summary['status']=='passed' and summary['owned_count']==50 and summary['selected_routes']==19
assert summary['audit_result_sha256']==sha(A/'result.json') and summary['source_cohort_sha256']==sha(F/'uniqueness-source-cohort.json')
assert run['exit_code']==0 and run['status']=='passed' and run['inputs_sha256']==sha(A/'inputs.json')
assert all(run[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound'])
assert '-DwarningAsError=true' in run['command']
co=read(F/'uniqueness-source-cohort.json');files=[]
for r in co['modules']:
 for ext,key in [('lean','source_sha256'),('olean','artifact_sha256')]:
  p=F/(r['module']+'.'+ext);assert sha(p)==r[key];files.append(p)
 b=F/r['build'];res=read(b/'result.json')
 assert sha(b/'result.json')==r['build_result_sha256'] and res['exit_code']==0 and res['bound_inputs_unchanged']
 assert res['inputs_sha256']==sha(b/'inputs.json')
 files.extend(p for p in b.rglob('*') if p.is_file())
for folder in ['uniqueness-build-1','relation-probe-1','relation-kernel-1','boolean-uniqueness-1','uniqueness-audit']:
 p=F/folder;assert p.is_dir(),folder;files.extend(x for x in p.rglob('*') if x.is_file())
for n in ['uniqueness-source-cohort.json','prepare_uniqueness_audit.py','freeze_uniqueness.py']:files.append(F/n)
Q.mkdir();origins={}
def copy(p,dest):
 out=Q/dest;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out)
 assert sha(p)==sha(out);origins[str(out.relative_to(Q))]=str(p)
for p in sorted(set(files)):copy(p,p.relative_to(F))
copy(peer,'reviews/audit-independent-review.json');copy(helpers[0],Path('reviews')/helpers[0].name)
for name,h in [
 ('output-uniqueness-source-review.json','89d464788d855c2b895171aa2e3aa9d48b529d228cab743d997d7fd4258c8e6f'),
 ('relation-uniqueness-source-review.json','9c7ac6a123e4747f60884ab0e56e29cadcf907df224abb527e536678d5fd2ea1'),
 ('uniqueness-meaning-source-review.json','0f1a784df1e223937e37f202688bcc303c4aa0d062c51a09dccfc60b74fc9afc')]:
 p=E/'reviews'/name;assert sha(p)==h;copy(p,Path('reviews')/name)
 r=read(p)
 for key in ['reviewed_files','reviewed_sha256']:
  for f,fh in r.get(key,{}).items():assert sha(Path(f))==fh
 if 'review_helper_sha256' in r:
  hs=[f for f in p.parent.glob('*.py') if sha(f)==r['review_helper_sha256']];assert len(hs)==1;copy(hs[0],Path('reviews')/hs[0].name)
for p in [J/'finite/checkpoint/manifest.json',E/'sentence-checkpoint/manifest.json']:
 copy(p,Path('upstream-manifests')/(p.parent.parent.name+'-'+p.parent.name+'.json'))
summary={**summary,'independent_review_sha256':sha(peer),
 'preserved_attempts':{'uniqueness-build-1':'Failed alias spelling; not a proof acceptance.',
  'relation-probe-1':'Runtime-only diagnostic, not a kernel acceptance theorem.',
  'relation-kernel-1':'Successful alternate kernel performance comparison; original relation-uniqueness-build-1 remains authoritative.',
  'boolean-uniqueness-1':'Same relation certificate checked by the separately sound Boolean checker; separate timing evidence.'},
 'full_joint_acceptance_claimed':False,'primitive_realization_uniqueness_claimed':False,
 'main_written':False,'original_written':False}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
pins={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'passed','files':pins,'source_origins':origins,'modules':3,'owned_count':50,'owned_theorems':15,'selected_routes':19,'scope':summary['scope'],'main_written':False,'original_written':False,'full_joint_acceptance_claimed':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
assert all(sha(Q/p)==h for p,h in pins.items())
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(pins)}))
