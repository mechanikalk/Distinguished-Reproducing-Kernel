"""Read-only replay of bounded section-Cauchy evidence; writes this review only."""
from pathlib import Path
from collections import Counter
import hashlib,json,re
D=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
summary=read(D/'summary.json');pins={}
def bind(p,h=None):
 p=Path(p).resolve();actual=sha(p)
 assert h is None or actual==h,(str(p),actual,h)
 pins[str(p)]=actual
 return actual
assert bind(D/'summary.json')=='e8c97f439d463aee0cf2b17f3b746ee852e97295fb060631fdd0dd900313bf03'
assert summary['status']=='strict-builds-and-complete-owned-builtin-axiom-inventory-passed'
for p,h in summary['reviewed_files'].items():bind(p,h)
expected={'NativeSectionEnergy','NativeSectionCauchySequences','NativeSectionCauchyQuotient','NativeSectionCauchyPositive','NativeSectionCompletedAction'}
assert len(summary['cohort'])==6
assert {r['module'] for r in summary['cohort']}==expected|{'SectionCauchyAxioms'}
for item in summary['cohort']:
 resultPath=Path(item['build']);base=resultPath.parent;r=read(resultPath);i=read(base/'inputs.json');m=item['module']
 bind(resultPath,item['build_sha256']);bind(base/'inputs.json',r['inputs_sha256']);bind(base/'output.log',r['output_log_sha256'])
 assert r['status']=='passed' and r['exit_code']==0 and r['inputs_unchanged']
 assert r['command']==i['command'] and r['LEAN_PATH']==i['LEAN_PATH']
 cmd=i['command'];assert '-DwarningAsError=true' in cmd and '-o' in cmd and '-i' not in cmd
 assert cmd[-1]==str(D/(m+'.lean')) and cmd[cmd.index('-o')+1]==r['artifact']
 bind(cmd[0],i['compiler_sha256'])
 for p in [D/(m+'.lean'),base/(m+'.lean')]:bind(p,item['source_sha256']);assert sha(p)==r['source_sha256']==i['source_sha256']
 for p in [D/(m+'.olean'),Path(r['artifact'])]:bind(p,item['artifact_sha256']);assert sha(p)==r['artifact_sha256']
 assert set(r['dependencies'])==set((base/'deps.stdout').read_text().splitlines())
 for p,h in r['dependencies'].items():bind(p,h)
 if m in expected:
  s=(D/(m+'.lean')).read_text()
  assert not re.search(r'(?m)^\s*(axiom|opaque)\s',s)
  assert not re.search(r'\b(sorry|admit)\b',s)
  assert not re.search(r'^import (Mathlib|Drk)',s,re.M)
a=read(D/'owned-axioms.json');rows=a['rows']
assert a['status']=='passed' and set(a['owned_modules'])==expected
assert len(rows)==a['owned_count']==summary['owned_count']==232
assert len({r['name'] for r in rows})==len(rows)
assert sum(r['is_theorem'] for r in rows)==a['theorem_count']==summary['theorem_count']==194
assert set(r['module'] for r in rows)==expected
assert dict(Counter(r['module'] for r in rows))==summary['module_counts']
assert dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows))==summary['axiom_distribution']=={'Classical.choice,Quot.sound,propext':202,'Quot.sound,propext':30}
assert len(a['actual_imports'])==summary['actual_import_count']==2086
assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
for r in rows:assert set(r['axioms']) <= {'Classical.choice','Quot.sound','propext'}
for suffix in ['positive_definite','pairing_self_zero_iff','evaluation_converges','pairing_converges','completedScale_mul','pairing_completedScale_left','pairing_completedScale_right']:
 matches=[r for r in rows if r['name']=='Concise.NativeSectionCauchy.'+suffix]
 assert len(matches)==1 and matches[0]['is_theorem']
bind(__file__)
report={'status':'passed','reviewer':'/root/membership_finish','unresolved':[],
 'scope':'Independent source/math and bounded strict-evidence/builtin-inventory review of five section-Cauchy modules. No new Lean invocation, full dependency graph or physical forest replay.',
 'findings':[
 'Read all five mathematical sources completely. Energy is derived from the prior finite kernel self-pairing; positivity, definiteness, parallelogram, scaling and evaluation/pairing estimates are proved, not added as structure fields.',
 'Energy-Cauchy and equivalence use rational squared-energy tolerances. Triangle and bounded-product estimates preserve the correct Cauchy side conditions, including heterogeneous scalar/section representative changes.',
 'Evaluation and pairing quotient lifts are well-defined with values in the actual constructed scalar Cauchy quotient. Finite embedding injectivity, Hermitian/sesquilinear laws, coherent reproduction and literal finite native kernel values are exact.',
 'Null self-pairing implies section equivalence to zero by the epsilon-squared argument and nonnegative finite energy. Convergence statements identify actual scalar quotient limits; they do not assume section-space completeness.',
 'Completed scalar action is constructed from termwise variable coefficients. Its continuity bound, representative independence, module identities and pairing/evaluation compatibility are derived.',
 'README correctly retains the Gaussian-rational ball and excludes unproved uniform completeness of this section quotient, injectivity of all-class evaluation, arbitrary function-space identification, full complex geometry, primitive forcing and native certificate membership.',
 'Checked the recorded collector selects declarations by compiled module ownership, uses builtin collectAxioms, and rejects owned/unexpected axioms and Mathlib/Drk module imports. Reproduced exported counts and axiom distributions without a second collector execution.'
 ],'inventory':{'owned_count':232,'theorem_count':194,'actual_import_count':2086,'axiom_distribution':summary['axiom_distribution'],'selected_build_count':6,'original_summary_pin_count':len(summary['reviewed_files'])},
 'reviewed_files':dict(sorted(pins.items()))}
out=D/'reviews/membership-independent-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'pins':len(pins),'status':report['status']}))
