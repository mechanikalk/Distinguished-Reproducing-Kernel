"""Read-only bounded preservation replay against the authenticated prior checkpoint."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
V=Path(__file__).resolve().parents[1]; R=V.parents[1]
U=R/'verification/work-native-section-completion'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
pins={};checks=0

def bind(p,h=None):
 global checks
 p=Path(p).resolve();actual=sha(p);checks+=1
 assert h is None or h==actual,{'path':str(p),'expected':h,'actual':actual}
 if str(p) in pins:assert pins[str(p)]==actual
 pins[str(p)]=actual
 return actual

cp=U/'checkpoint.json';prp=U/'reviews/preservation.json'
bind(cp,'8fa9c80601e3d14558898d0aac15cfd9b4ed858c6d23215bb8b34bf384b648a6')
bind(prp,'4b241adfbfda63a4dddfe73ebf668330b26dc595fa16491923b69acd9596627c')
prior=read(cp);pr=read(prp)
assert pr['status']=='preservation-checks-passed' and not pr['unresolved']
for p,h in pr['reviewed_files'].items():bind(p,h)
for row in prior['modules']:
 for f in ['source','artifact','build_result']:bind(row[f],row[f+'_sha256'])
for p,h in prior['evidence'].items():bind(p,h)
# Recompute original snapshot deviations, rather than merely copying prior conclusions.
snap=read(R/'provenance/source-snapshot.json');diffs=[]
for rel,h in snap['files'].items():
 assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
 actual=bind(Path(snap['source'])/rel)
 if actual!=h:diffs.append({'relative_path':rel,'expected':h,'actual':actual})
assert len(snap['files'])==1830 and diffs==pr['known_metadata_differences']
assert len(diffs)==1 and diffs[0]['relative_path']=='papers/no-free-parameters/.DS_Store'
bind(Path(__file__))
report={'status':'preservation-checks-passed','time_utc':datetime.now(timezone.utc).isoformat(),'unresolved':[],
'original_written':False,'original_snapshot_files_compared':1830,'known_metadata_differences':diffs,
'all_original_nonmetadata_snapshot_files_unchanged':True,'top_level_README_unchanged':True,
'prior_U_modules_preserved':len(prior['modules']),'prior_U_evidence_files_preserved':len(prior['evidence']),
'inherited_prior_preservation_files_rehashed':len(pr['reviewed_files']),
'hash_comparisons':checks,'distinct_current_file_pins':len(pins),'reviewed_files':dict(sorted(pins.items())),
'scope':'Authenticated U checkpoint and preservation report; all inherited exact preservation pins and all U module source/artifact/build/evidence pins rehashed; original1830snapshot deviations recomputed. No old emitter/build invoked, no writes to original or prior sources, no assertion about unlisted original files.'}
with (V/'reviews/preservation.json').open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k] for k in ['status','hash_comparisons','distinct_current_file_pins','prior_U_modules_preserved']}))
