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
assert len(rows)==a['owned_count']==s['owned_count']==167
assert sum(r['is_theorem'] for r in rows)==a['theorem_count']==s['theorem_count']==102
assert len({r['name'] for r in rows})==len(rows)
assert set(a['owned_modules'])=={'NativeHyperbolicWordFeatures','NativeHyperbolicFiniteFeatures','NativeHyperbolicFiniteGram'}
assert dict(Counter(r['module'] for r in rows))==s['module_counts']
axes=dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows));assert axes==s['axiom_distribution']
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
assert len(a['actual_imports'])==s['actual_import_count']==2066
# Independent exact finite feature/conjugation check for the definitions reviewed.
zero=(F(0),F(0));one=(F(1),F(0))
add=lambda a,b:(a[0]+b[0],a[1]+b[1])
mul=lambda a,b:(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
star=lambda a:(a[0],-a[1])
def sm(xs):
 out=zero
 for x in xs:out=add(out,x)
 return out
def pw(x,n):
 out=one
 for _ in range(n):out=mul(out,x)
 return out
def mon(z,w):
 out=one
 for bit in w:out=mul(z[bit],out)
 return out
def overlap(z,w):return sm(mul(z[j],star(w[j])) for j in range(2))
def features(n,z):return [star(mon(z,w)) for k in range(n) for w in product([0,1],repeat=k)]
def weights(n):return [F((k+1)*(k+2),2) for k in range(n) for _ in product([0,1],repeat=k)]
def pairing(n,c,d):return sm(mul((v,F(0)),mul(star(a),b)) for v,a,b in zip(weights(n),c,d))
def part(n,t):return sm(mul((F((k+1)*(k+2),2),F(0)),pw(t,k)) for k in range(n))
z=((F(1,3),F(1,5)),(F(-2,7),F(1,4)));w=((F(-1,6),F(1,2)),(F(2,5),F(-1,9)))
rs=[((F(3,7),F(1,6)),z),((F(-2,5),F(2,3)),w)]
for n in range(6):
 for x,y in [(z,w),(z,z),(w,z)]:assert pairing(n,features(n,x),features(n,y))==part(n,overlap(x,y))
 vector=[sm(mul(c,features(n,x)[j]) for c,x in rs) for j in range(len(weights(n)))]
 g=sm(mul(star(c),sm(mul(d,part(n,overlap(x,y))) for d,y in rs)) for c,x in rs)
 assert g==pairing(n,vector,vector) and g[1]==0 and g[0]>=0
bind(D/'summary.json');bind(Path(__file__))
report={'status':'independent-source-and-bounded-evidence-review-passed','unresolved':[],
'summary_sha256':sha(D/'summary.json'),'reviewed_files':dict(sorted(pins.items())),
'counts':{'owned':167,'theorems':102,'imports':2066,'pins':len(pins)},'axiom_distribution':axes,
'independent_exact_arithmetic_checks':'Six cutoffs 0..5; tensor/coherent Gram orientation and weighted row Gram agree exactly over Fraction Gaussian pairs, including nonnegative diagonal.',
'source_review':[
'Word n has 2^n binary words. Recursive sumWord gives the binomial tensor Gram identity without a minimal-coordinate claim.',
'The direct-sum feature carrier covers degrees strictly below n and uses the proved positive triangular coefficientRat values.',
'Pairing diagonal equals the explicitly nonnegative rational energy; zero energy forces every feature coordinate to vanish. The argument does not infer injectivity of synthesis on redundant words.',
'Coherent vectors are conjugated monomials. Consequently the antilinear-first pairing reproduces synthesis and has Gram exactly partialSum n overlap.',
'Finite rowVector, double Gram sum and nonnegative energy agree; the result is finite PSD for arbitrary points. Ball premises are retained only in the exact reciprocal-kernel remainder theorem.',
'No PSD, inner-product, rank, completion or full-carrier selection assumption is supplied as a structure field or theorem premise. Constructed Gaussian field and standard Lean axiom dependencies remain.',
'All three final mathematical sources were read. Strict source/snapshot/artifact/direct-import/compiler pins and compiled builtin owner inventory were independently replayed. This is not a new full artifact forest or type/body graph audit.'
]}
out=D/'reviews/membership-independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'pins':len(pins),'status':report['status']}))
