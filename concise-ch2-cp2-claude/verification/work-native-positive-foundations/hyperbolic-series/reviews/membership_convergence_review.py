from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from math import comb
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=R/'verification/work-native-positive-foundations/hyperbolic-series'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text());pins={}
def bind(p,h=None):
 p=Path(p);p=p if p.is_absolute() else R/p;p=p.resolve();a=sha(p);assert h is None or a==h,(p,a,h);pins[str(p)]=a;return a
s=read(D/'summary.json');assert s['status']=='strict-builds-and-complete-owned-builtin-axiom-inventory-passed'
for p,h in s['reviewed_files'].items():bind(p,h)
for c in s['cohort']:
 b=Path(c['strict_build']).parent;v=read(b/'result.json');i=read(b/'inputs.json');m=c['module']
 assert v['status']=='passed' and v['exit_code']==0 and v['inputs_unchanged']
 assert v['command']==i['command'] and '-DwarningAsError=true' in v['command'] and not any(x in v['command'] for x in ['-i','-c'])
 bind(b/'result.json',c['strict_build_sha256']);bind(b/'inputs.json',v['inputs_sha256']);bind(b/'output.log',v['output_log_sha256'])
 for p in [D/(m+'.lean'),b/(m+'.lean')]:bind(p,v['source_sha256'])
 for p in [D/(m+'.olean'),b/(m+'.olean')]:bind(p,v['artifact_sha256'])
 for p,h in v['dependencies'].items():bind(p,h)
a=read(D/'owned-axioms.json');rows=a['rows'];assert a['status']=='passed'
assert len(rows)==len({r['name'] for r in rows})==a['owned_count']==s['owned_count']==179
assert sum(r['is_theorem'] for r in rows)==a['theorem_count']==s['theorem_count']==157
assert dict(Counter(r['module'] for r in rows))==s['owner_counts_by_module']
axes=dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows));assert axes==s['axiom_distribution']
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
assert len(a['actual_imports'])==s['actual_import_count_including_Lean_inventory']==2065
prior=D/'reviews/foundation-status-series-source-review.json';bind(prior)
checks=0
for n in [10,11,20,40]:
 assert F(n**6,46080)<=comb(n,6);checks+=1
 for d in [F(0),F(1,9),F(1),F(4)]:
  assert sum(F(comb(n,k))*d**k for k in range(7))<=(1+d)**n
  assert F(n**6,46080)*d**6 <= (1+d)**n;checks+=2
 for q in [F(1,10),F(1,2),F(9,10)]:
  g=(1-q)/q
  assert q**n*n**6*g**6<=46080
  assert q**n*(n+2)**4<=F(737280)/(g**6*n**2);checks+=2
bind(D/'summary.json');bind(Path(__file__))
out={'status':'independent-source-and-bounded-evidence-review-passed','unresolved':[],
'summary_sha256':sha(D/'summary.json'),'reviewed_files':dict(sorted(pins.items())),
'owned_count':179,'theorem_count':157,'actual_import_count':2065,'axiom_distribution':axes,
'earlier_two_module_review_sha256':sha(prior),'new_sources_reviewed':['NativeRationalBinomialBound','NativeHyperbolicConvergence'],
'exact_rational_boundary_checks':checks,
'findings':[
'Read both new sources fully. Pascal recursion derives coefficients through degree six and the finite truncation recurrence; no infinite binomial theorem is assumed.',
'For n>=10, each falling factor is at least n/2; 720*64=46080 gives the degree-six lower bound. The quartic domination multiplies by16, giving737280. Signs/nonzero denominators are proved at every rational cancellation.',
'Geometric smallness treats q=0 separately and0<q<1 via gap(q)=(1-q)/q. Rat.ceil supplies an actual cutoff; the conclusion quantifies over every n beyond that cutoff, not just a subsequence.',
'remainder_small scales the polynomial-geometric tolerance by the positive squared norm of the actual cubic denominator. native_ball_error_small derives both scalar hypotheses from the actual Ball-domain results and rewrites the exact native kernel remainder.',
'Convergence is proved in rational epsilon and squared Gaussian modulus to a specified existing kernel value. This neither supplies an analytic completion nor selects a full primitive scalar carrier. It assumes no limit, PSD, topology or Hilbert structure.',
'All four selected strict build/source/snapshot/artifact/direct-import/compiler evidence and owned builtin axiom counts were replayed. The earlier two-module peer source review is preserved and bound; no new full type/body or physical import-forest audit was performed.'
]}
p=D/'reviews/membership-convergence-independent-review.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'pins':len(pins),'checks':checks}))
