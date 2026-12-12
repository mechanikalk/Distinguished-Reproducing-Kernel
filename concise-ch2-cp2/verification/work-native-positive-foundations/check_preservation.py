"""Read-only preservation checks; writes one new continuation report only."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
T=Path(__file__).resolve().parent;R=T.parents[1]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
counts={};pins={}
def verify(name,files):
 for p,h in files.items():
  assert sha(p)==h,p
 counts[name]=len(files)
def pin(p):pins[str(p)]=sha(p)
snapshot=R/'provenance/source-snapshot.json';s=read(snapshot);pin(snapshot)
diffs=[]
for rel,h in s['files'].items():
 p=Path(s['source'])/rel
 if sha(p)!=h:diffs.append({'relative_path':rel,'expected':h,'actual':sha(p)})
prior_pres=R/'verification/work-native-scalar-identification/reviews/preservation.json'
assert diffs==read(prior_pres)['original_snapshot']['known_metadata_differences']
verify('copied_Drk_snapshot',{str(R/p):h for p,h in s['files'].items() if p.startswith('Drk/')})
for prefix in ['work-native-foundations','work-datum-foundations','work-native-scalar-identification']:
 p=R/'verification'/prefix/'checkpoint.json';d=read(p);pin(p)
 for field in ['source','artifact','build_result']:
  verify(prefix+'_'+field,{r[field]:r[field+'_sha256'] for r in d['modules']})
old=read(R/'verification/work-native-scalar-identification/checkpoint.json')
assert sha(T/'provenance/README-before-positive-foundations.md')==old['evidence'][str(R/'README.md')]
a=R/'verification/work-native-joint-integration/main-application/main-lake-build/inputs.json'
b=R/'verification/work-native-joint-integration/main-application/main-proof-build-no-ilean/result.json'
pin(a);pin(b)
for key in ['preserved_source_files','prior_Concise_primary_artifacts']:verify(key,read(a)[key])
verify('installed_Joint_sources',read(b)['source_files'])
verify('installed_Joint_artifacts',{v['artifact']:v['artifact_sha256'] for v in read(b)['owned_artifacts']})
manifests=[Path(v['manifest']) for v in read(prior_pres)['previous_frozen_packages'].values()]
manifests.append(R/'verification/work-native-scalar-identification/field-universality/checkpoint/manifest.json')
for p in manifests:
 pin(p);verify('frozen:'+str(p.relative_to(R)),{str(p.parent/k):v for k,v in read(p)['files'].items()})
report={'status':'preservation-checks-passed','time_utc':datetime.now(timezone.utc).isoformat(),'unresolved':[],
 'original_snapshot_files_compared':len(s['files']),'known_metadata_differences':diffs,
 'all_original_nonmetadata_snapshot_files_unchanged':True,'original_written':False,
 'counts':counts,'reviewed_files':pins,'scope':'Read-only hashes of original snapshot, copied Drk, installed Concise and Joint sources/primary artifacts, prior F/D/E proof modules and frozen package manifests. No whole-project rebuild.'}
with (T/'reviews/preservation.json').open('x') as out:json.dump(report,out,indent=2);out.write('\n')
print(json.dumps({'status':report['status'],'comparisons':sum(counts.values()),'original_files':len(s['files'])}))
