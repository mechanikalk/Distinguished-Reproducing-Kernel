"""Read-only replay of bounded source/build/owned inventory evidence; no Lean invocation."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from itertools import product
import hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D=R/'verification/work-native-section-completion/kernel-radical'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
pins={}
def bind(p,h=None):
 p=Path(p);p=p if p.is_absolute() else R/p;p=p.resolve();a=sha(p);assert h is None or a==h,(p,h,a);pins[str(p)]=a;return a
s=read(D/'summary.json');assert s['status']=='strict-builds-and-complete-owned-builtin-axiom-inventory-passed'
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
a=read(D/'owned-axioms.json');assert a['status']=='passed';rows=a['rows']
assert len(rows)==a['owned_count']==s['owned_count']==69
assert sum(r['is_theorem'] for r in rows)==a['theorem_count']==s['theorem_count']==63
assert len({r['name'] for r in rows})==len(rows)
assert set(a['owned_modules'])=={'NativeHyperbolicGramAlgebra','NativeHyperbolicGramRadical'}
assert dict(Counter(r['module'] for r in rows))==s['module_counts']
axes=dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows));assert axes==s['axiom_distribution']
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
assert len(a['actual_imports'])==s['actual_import_count']==2073

bind(D/'summary.json');bind(Path(__file__))
report={'status':'independent-source-and-bounded-evidence-review-passed','unresolved':[],
'summary_sha256':sha(D/'summary.json'),'reviewed_files':dict(sorted(pins.items())),
'owned_count':69,'theorem_count':63,'actual_import_count':2073,'axiom_distribution':axes,
'findings':[
'Read both sources fully. The kernel, response and Gram are aliases of the preceding exact native hyperbolic operations. Hermitian kernel symmetry is derived from overlap conjugation and genuine inverse conjugation, with no replacement kernel.',
'BallRows explicitly records all finite row centres in the existing Gaussian-rational ball. Append and scale preserve the domain; the derived Gram algebra is conjugate linear in the first row list and linear in the second.',
'Null orthogonality follows from exact finite PSD applied to s*a+b, with s=ofRat(-(d+1)/norm c)*c for nonzero cross-Gram c and nonnegative b-diagonal d. The proved norm nonzero justifies the inverse; the computed diagonal d-2*(d+1) contradicts nonnegativity.',
'The radical equivalence is precisely self-Gram zero iff response zero at every ball point. Singleton rows prove the forward implication via Hermitian involution, and direct finite summation proves the reverse.',
'Cauchy-Schwarz treats zero a-diagonal by null orthogonality; in the positive case the explicit perturbation (-c)*a+ofRat(ar)*b yields ar*(ar*br-norm c)>=0. Positive ar is proved before rational cancellation.',
'No inner-product, PSD, nondegeneracy, Cauchy-Schwarz or radical law is supplied as a new hypothesis. Previously proved exact PSD, the constructed Gaussian field, explicit ball domain and measured Lean axioms remain.',
'All selected strict source/snapshot/artifact/compiler/direct-import pins and all-owned compiled builtin axiom counts were independently replayed. No Lean compile or new full import-forest/type-body graph audit was run. These two modules do not assert completion, full complex-carrier identification or primitive datum uniqueness.'
]}
out=D/'reviews/membership-independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(out),'sha256':sha(out),'pins':len(pins),'status':report['status']}))
