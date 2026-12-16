"""Read-only replay of bounded source/build/owned inventory evidence; no Lean invocation."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from itertools import product
import hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D=R/'verification/work-native-positive-foundations/noncompact-sections'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
pins={}
def bind(p,h=None):
 p=Path(p);p=p if p.is_absolute() else R/p;p=p.resolve();a=sha(p);assert h is None or a==h,(p,h,a);pins[str(p)]=a;return a
s=read(D/'exact-positive-summary.json');assert s['status']=='strict-builds-and-complete-owned-builtin-axiom-inventory-passed'
for p,h in s['reviewed_files'].items():bind(p,h)
for c in s['cohort']:
 b=Path(c['build']).parent;v=read(b/'result.json');i=read(b/'inputs.json');m=c['module']
 assert v['status']=='passed' and v['exit_code']==0 and v['inputs_unchanged']
 assert v['command']==i['command'] and '-DwarningAsError=true' in v['command'] and '-i' not in v['command']
 bind(b/'result.json',c['build_sha256']);bind(b/'inputs.json',v['inputs_sha256']);bind(b/'output.log',v['output_log_sha256'])
 for p in [D/(m+'.lean'),b/(m+'.lean')]:bind(p,v['source_sha256'])
 for p in [D/(m+'.olean'),b/(m+'.olean')]:bind(p,v['artifact_sha256'])
 for p,h in v['dependencies'].items():bind(p,h)
 assert not re.search(r'(?m)^\s*(?:axiom|sorry)\b', (D/(m+'.lean')).read_text())
a=read(D/'exact-positive-owned-axioms.json');assert a['status']=='passed';rows=a['rows']
assert len(rows)==a['owned_count']==s['owned_count']==35
assert sum(r['is_theorem'] for r in rows)==a['theorem_count']==s['theorem_count']==31
assert len({r['name'] for r in rows})==len(rows)
assert set(a['owned_modules'])=={'NativeHyperbolicFiniteLimits','NativeHyperbolicKernelPositive'}
assert dict(Counter(r['module'] for r in rows))==s['module_counts']
axes=dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows));assert axes==s['axiom_distribution']
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
assert len(a['actual_imports'])==s['actual_import_count']==2071

prior=D/'reviews/membership-independent-review.json'
convergence=D.parent/'hyperbolic-series/reviews/membership-convergence-independent-review.json'
for p in [prior,convergence,D/'exact-positive-summary.json',Path(__file__)]:bind(p)
report={'status':'independent-source-and-bounded-evidence-review-passed','unresolved':[],
'summary_sha256':sha(D/'exact-positive-summary.json'),'reviewed_files':dict(sorted(pins.items())),
'owned_count':35,'theorem_count':31,'actual_import_count':2071,'axiom_distribution':axes,
'prior_finite_features_review_sha256':sha(prior),'convergence_review_sha256':sha(convergence),
'findings':[
'Read both new sources fully. Converges is rational epsilon/squared Gaussian modulus with one cutoff for all later indices. Addition and fixed scaling preserve it by explicit finite inequalities; no topology or complete field is imported.',
'The nonnegative-real limit lemma uses the assumed concrete limit value: a nonzero imaginary part or negative real part creates a positive rational squared-error threshold contradicted by eventual closeness. It does not assert convergence or existence of arbitrary limits.',
'kernel_converges applies the separately proved exact native Ball-kernel convergence and reverses subtraction using norm_neg. Finite list induction derives rowsSection and Gram convergence, retaining every Ball hypothesis.',
'exact_kernel_positive combines the existing finite positive Gram theorem with the proved convergence and closedness of nonnegative real values. Its only geometric premise is that every finite row point belongs to the actual Gaussian-rational Ball. No PSD, convergence, inner-product or completion premise is passed to the final theorem.',
'The kernel and rowsSection are definitionally the existing NativeJointGenericSentence operations for the hyperbolic face; no alternative positive surrogate replaces the target.',
'Conclusion is finite positive semidefiniteness, not strict definiteness for arbitrary lists, infinite Hilbert completion, full complex-carrier selection or primitive whole-datum uniqueness. Constructed field and measured Lean axioms remain.',
'Independently replayed all selected strict source/snapshot/artifact/compiler/direct-import pins and the bounded compiled all-owned builtin axiom inventory. Original three-module feature review and new convergence review are bound without mutation. No compilation or fresh full artifact-forest/type-body graph audit.'
]}
out=D/'reviews/membership-exact-positive-independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'pins':len(pins),'status':report['status']}))
