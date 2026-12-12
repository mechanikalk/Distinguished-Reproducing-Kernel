"""Append-only bounded preservation replay. Reads old sources/artifacts only;
never invokes Lean, Lake, an emitter, or any prior one-shot script."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
U=R/'verification/work-native-section-completion';T=R/'verification/work-native-positive-foundations'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
pins={};counts={};checks=0

def bind(p,expected=None):
 global checks
 p=Path(p);assert p.is_absolute(),p
 actual=sha(p);checks+=1
 assert expected is None or actual==expected,{'path':str(p),'expected':expected,'actual':actual}
 if str(p) in pins:assert pins[str(p)]==actual,p
 pins[str(p)]=actual
 return actual

def verify(name,files):
 for p,h in files.items():bind(p,h)
 counts[name]=len(files)

prior_report=T/'reviews/preservation.json';pr=read(prior_report)
assert pr['status']=='preservation-checks-passed' and pr['unresolved']==[]
bind(prior_report)
# Authenticate each inherited pointer before consuming its manifest contents.
verify('prior_preservation_manifest_pointers',pr['reviewed_files'])
sp=R/'provenance/source-snapshot.json';snap=read(sp)
assert len(snap['files'])==pr['original_snapshot_files_compared']==1830
original_root=Path(snap['source']);assert original_root.is_absolute()
diffs=[]
for rel,h in snap['files'].items():
 assert not Path(rel).is_absolute() and '..' not in Path(rel).parts,rel
 p=original_root/rel;actual=bind(p)
 if actual!=h:diffs.append({'relative_path':rel,'expected':h,'actual':actual})
assert diffs==pr['known_metadata_differences'],diffs
assert len(diffs)==1 and diffs[0]['relative_path']=='papers/no-free-parameters/.DS_Store'
counts['original_snapshot']=len(snap['files'])
verify('copied_Drk_snapshot',{str(R/p):h for p,h in snap['files'].items() if p.startswith('Drk/')})
# Preserve exact previous selected modules, without assuming their old README pins
# should match the deliberately updated top-level README from later checkpoints.
for prefix in ['work-native-foundations','work-datum-foundations','work-native-scalar-identification']:
 cp=R/'verification'/prefix/'checkpoint.json';data=read(cp)
 for field in ['source','artifact','build_result']:
  verify(prefix+'_'+field,{row[field]:row[field+'_sha256'] for row in data['modules']})
# All T modules and evidence, including the current top-level README, are unchanged.
tcp=T/'checkpoint.json';tc=read(tcp);bind(tcp)
assert len(tc['modules'])==24
for field in ['source','artifact','build_result']:
 verify('work-native-positive-foundations_'+field,{row[field]:row[field+'_sha256'] for row in tc['modules']})
verify('work-native-positive-foundations_evidence',tc['evidence'])
assert str(R/'README.md') in tc['evidence']
# Historical original README snapshot remains tied to E's checkpoint.
e=read(R/'verification/work-native-scalar-identification/checkpoint.json')
bind(T/'provenance/README-before-positive-foundations.md',e['evidence'][str(R/'README.md')])
# Installed main-copy preservation uses only hash-authenticated inherited receipts.
lake=R/'verification/work-native-joint-integration/main-application/main-lake-build/inputs.json'
proof=R/'verification/work-native-joint-integration/main-application/main-proof-build-no-ilean/result.json'
for key in ['preserved_source_files','prior_Concise_primary_artifacts']:verify(key,read(lake)[key])
pb=read(proof)
verify('installed_Joint_sources',pb['source_files'])
verify('installed_Joint_artifacts',{v['artifact']:v['artifact_sha256'] for v in pb['owned_artifacts']})
# Frozen manifests were first rehashed against T's preserved exact pointers.
manifests=[]
for path,h in pr['reviewed_files'].items():
 p=Path(path)
 if p.name=='manifest.json':
  data=read(p);files={}
  for rel,digest in data['files'].items():
   assert not Path(rel).is_absolute() and '..' not in Path(rel).parts,rel
   files[str(p.parent/rel)]=digest
  name='frozen:'+str(p.relative_to(R));verify(name,files)
  assert counts[name]==pr['counts'][name]
  manifests.append({'manifest':str(p),'manifest_sha256':h,'file_count':len(files)})
assert len(manifests)==24
# All inherited count categories are reproduced, rather than trusting summaries.
for name,n in pr['counts'].items():assert counts[name]==n,(name,counts.get(name),n)
bind(Path(__file__).resolve())
report={'status':'preservation-checks-passed','time_utc':datetime.now(timezone.utc).isoformat(),
'unresolved':[],'original_snapshot_files_compared':1830,'known_metadata_differences':diffs,
'all_original_nonmetadata_snapshot_files_unchanged':True,'original_written':False,
'prior_T_modules_preserved':24,'top_level_README_unchanged':True,
'counts':counts,'hash_comparisons':checks,'distinct_current_file_pins':len(pins),
'prior_preservation_report_sha256':sha(prior_report),'prior_T_checkpoint_sha256':sha(tcp),
'frozen_packages':manifests,'reviewed_files':dict(sorted(pins.items())),
'scope':'Read-only exact hash replay of 1830 original snapshot entries with only the previously recorded identical .DS_Store difference; copied Drk; prior F/D/E/T selected module sources, artifacts and build receipts; all T checkpoint evidence and current R/README; installed Concise/Joint preservation; 24 inherited frozen manifests and every listed file. No original or old source writes, no old script/emitter invoked, no compiler/build, no claim about unlisted original files.'}
out=U/'reviews/preservation.json'
with out.open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'status':report['status'],'counts':counts,
 'distinct_pins':len(pins),'comparisons':checks,'known_metadata_differences':diffs},indent=2))
