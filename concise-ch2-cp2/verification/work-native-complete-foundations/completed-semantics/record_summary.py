from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
selected={'NativeCompletedScalarAlgebra': 'algebra-1', 'NativeCompletedPolynomialMeaning': 'polynomial-1', 'NativeCompletedEqualityMeaning': 'equality-1', 'NativeCompletedReflectionMeaning': 'reflection-1', 'NativeCompletedRationalNormalization': 'rational-1', 'NativeCompletedGuardedEquality': 'guarded-equality-1', 'NativeCompletedGuardedReflection': 'guarded-reflection-1', 'NativeCompletedCheckerSoundness': 'checker-1', 'NativeCompletedPositiveConclusions': 'positive-1', 'NativeCompletedInverseConclusions': 'inverse-1', 'NativeCompletedJointMeaning': 'joint-1', 'CompletedSemanticsAxioms': 'inventory-1'}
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
assert set(r['module'] for r in a['rows'])==set(selected)-{'CompletedSemanticsAxioms'}
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
for row in a['rows']:assert set(row['axioms']) <= {'propext','Quot.sound','Classical.choice'}
routes={}
for row in a['rows']:
 if row['name'].endswith(('checkEq_sound','check_sound','inferTyped_sound','rules_sound','old_rules_sound','laws','of_code','of_old_code','anisotropy_from_code','halving_from_code','inverse_from_old_code','uniqueness_from_old_code','inverse_from_positive_code','uniqueness_from_positive_code','raw_of_accepted','generic_of_accepted','joint_sentence','completed_datum_sentence')):
  routes[row['name']]=row['axioms']
for n in ['owned-axioms.json','README.md','record_summary.py','adaptation-provenance.json','consequences-adaptation-provenance.json']:bind(D/n)
out={'status':'strict-builds-and-complete-owned-builtin-axiom-inventory-passed','cohort':cohort,
'owned_count':a['owned_count'],'theorem_count':a['theorem_count'],
'module_counts':dict(Counter(r['module'] for r in a['rows'])),
'axiom_distribution':dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in a['rows'])),
'actual_import_count':len(a['actual_imports']),'Mathlib_Drk_imports_absent':True,
'important_axiom_routes':routes,
'scope':['Actual constructed Cauchy quotient scalar operations; ops definitionally NativeCompletedDatumBridge.scalarOps.', 'Unrestricted original guarded scalar reflection and finite-combined RuleSound; no empty-guard or inverse-free premise in final soundness.', 'Positive-checker soundness with derived characteristic zero and quotient anisotropy, retaining its stronger-calculus boundary.', 'Exact old/positive numeric certificates yield anisotropy, halving, inverse laws and uniqueness; arbitrary-code boundaries avoid target theorem lookup.', 'Actual original full joint certificate yields exact conditional GenericSentence over the completed datum; native Generated/Admitted antecedents retained.', 'No Mathlib, Drk or ComplexInterpretation; measured Lean foundations and constructed carrier remain. No carrier-free datum identification or execution membership claimed.', 'Bounded strict build/input pin checks and complete-owned builtin axiom inventory; no full physical forest or dependency graph audit.'],
'reviewed_files':dict(sorted(pins.items()))}
p=D/'summary.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'path':str(p),'sha256':sha(p),'owned':a['owned_count'],'theorems':a['theorem_count'],'axioms':out['axiom_distribution'],'pins':len(pins),'important_axiom_routes':routes},indent=2))
