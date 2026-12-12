from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
selected={'NativePositiveCore':'core-1','NativePositiveMeaning':'meaning-2','NativePositiveGaussian':'gaussian-1','NativePositiveCertificates':'certificates-1','NativePositiveCodecs':'codecs-2','NativePositiveConclusions':'conclusions-1','PositiveAxioms':'inventory-1'}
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
assert set(r['module'] for r in a['rows'])==set(selected)-{'PositiveAxioms'}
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
'scope':['New general norm-sum-zero component elimination and positive numeral nonzero rules, each checked syntactically.','Every old Boolean proof check is preserved through a universal embedding. This is not proof-theoretic conservativity and new certificates do not claim old-checker acceptance.','All new rule soundness premises are proved for the concrete Gaussian rational field; all original guarded rules retain their established soundness.','Actual closed anisotropy, two-nonzero and halving proof trees, exact complete payload/formula/proof codecs, numeric acceptance and exact concrete meanings.','Constructed scalar carrier and measured Lean foundational axioms retained; no full complex-carrier selection, completion, primitive uniqueness or execution-source admission discharge.','Bounded strict build plus compiled full-owned builtin axiom inventory; no fresh full import-artifact forest or type/body graph audit.'],
'reviewed_files':dict(sorted(pins.items()))}
p=D/'summary.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'path':str(p),'sha256':sha(p),'owned':a['owned_count'],'theorems':a['theorem_count'],'axioms':out['axiom_distribution'],'pins':len(pins),'acceptance_and_preservation_axioms':routes},indent=2))
