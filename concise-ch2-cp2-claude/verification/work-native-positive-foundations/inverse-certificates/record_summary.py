from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
selected={'NativeInverseCertificates':'raw-1','NativeInverseCodes':'codes-1','NativeInverseConclusions':'conclusions-2','InverseAxioms':'inventory-2'}
pins={};cohort=[]
def bind(p,h=None):
 p=Path(p).resolve();a=sha(p);assert h is None or a==h,(p,a,h);pins[str(p)]=a;return a
for mod,attempt in selected.items():
 b=D/'builds'/attempt;v=read(b/'result.json');i=read(b/'inputs.json')
 assert v['status']=='passed' and v['exit_code']==0 and v['all_inputs_unchanged']
 assert '-DwarningAsError=true' in i['command'] and '-o' in i['command'] and '-i' not in i['command']
 bind(D/(mod+'.lean'),v['source_sha256']);bind(b/(mod+'.lean'),v['source_sha256'])
 bind(D/(mod+'.olean'),v['artifact_sha256']);bind(b/(mod+'.olean'),v['artifact_sha256'])
 bind(b/'inputs.json',v['inputs_sha256']);bind(b/'output.log',v['output_log_sha256'])
 for p,h in i['files'].items():bind(p,h)
 for n in ['result.json','deps.stdout','deps.stderr']:bind(b/n)
 cohort.append({'module':mod,'build':str(b),'source_sha256':v['source_sha256'],'artifact_sha256':v['artifact_sha256'],'result_sha256':sha(b/'result.json')})
a=read(D/'owned-axioms.json');assert a['status']=='passed'
assert a['owned_count']==len(a['rows']) and a['theorem_count']==sum(r['is_theorem'] for r in a['rows'])
assert set(r['module'] for r in a['rows'])==set(selected)-{'InverseAxioms'}
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
for row in a['rows']:assert set(row['axioms']) <= {'propext','Quot.sound','Classical.choice'}
routes={}
for row in a['rows']:
 if row['name'].endswith(('_accepted','old_check_preserved','combined_check_preserved','zero_numeral_rejected')):
  routes[row['name']]=row['axioms']
for n in ['owned-axioms.json','README.md','record_summary.py']:bind(D/n)
out={'status':'strict-builds-and-complete-owned-builtin-axiom-inventory-passed','cohort':cohort,
'owned_count':a['owned_count'],'theorem_count':a['theorem_count'],
'module_counts':dict(Counter(r['module'] for r in a['rows'])),
'axiom_distribution':dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in a['rows'])),
'actual_import_count':len(a['actual_imports']),'Mathlib_Drk_imports_absent':True,
'acceptance_and_preservation_axioms':routes,
'scope':['Existing scalar reflection rules certify left/right inverse laws and inverse uniqueness with explicit nonzero guards.','Both unchanged combined numeric checker acceptance and exact positive tag-only mapping acceptance are established; no new positive rule occurs in these proofs.','Exact constructed Gaussian meanings follow from both original and positive accepted codes through generic arbitrary-code soundness boundaries.','Measured Lean foundations and constructed scalar carrier remain; no execution membership, carrier selection or completion is asserted.','Bounded strict source/artifact/direct-import pins and complete-owned builtin axiom inventory; no fresh full forest or type/body audit.'],
'reviewed_files':dict(sorted(pins.items()))}
p=D/'summary.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'path':str(p),'sha256':sha(p),'owned':a['owned_count'],'theorems':a['theorem_count'],'axioms':out['axiom_distribution'],'pins':len(pins),'acceptance_and_preservation_axioms':routes},indent=2))
