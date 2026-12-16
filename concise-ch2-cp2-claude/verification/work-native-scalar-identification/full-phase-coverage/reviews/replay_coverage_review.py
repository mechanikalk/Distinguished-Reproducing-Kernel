from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
s=json.loads((D/'coverage-summary.json').read_text()); pins=dict(s['reviewed_files'])
for p,h in pins.items():assert sha(p)==h,p
for row in s['cohort']:
 source=Path(row['source']);art=Path(row['artifact']);res=Path(row['strict_build']);r=json.loads(res.read_text());inp=res.with_name('inputs.json');i=json.loads(inp.read_text())
 assert r['status']=='passed' and r['exit_code']==0 and r['all_inputs_unchanged']
 assert sha(source)==row['source_sha256']==r['source_sha256']==sha(i['source_snapshot'])
 assert sha(art)==row['artifact_sha256']==r['artifact_sha256']==sha(res.with_name(art.name))
 assert sha(res)==row['strict_build_sha256'] and sha(inp)==r['inputs_sha256'] and sha(res.with_name('output.log'))==r['output_log_sha256']
 assert '-DwarningAsError=true' in i['command'] and '-o' in i['command'] and '-i' not in i['command'] and '-c' not in i['command']
 for p,h in i['files'].items():assert sha(p)==h,p
 for p in (source,art,res,inp,res.with_name('output.log'),Path(i['source_snapshot'])):pins[str(p)]=sha(p)
a=json.loads((D/'coverage-owned-axioms.json').read_text());rows=a['rows'];assert a['status']=='passed'
assert len(rows)==len({r['name'] for r in rows})==s['owned_count']==26
assert sum(r['is_theorem'] for r in rows)==s['theorem_count']==24
assert all(r['module']=='NativeFullPhaseCoverage' for r in rows)
assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
c=Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows);assert dict(c)==s['axiom_distribution']
assert any(m.startswith('Mathlib') for m in a['actual_imports']) and not any(m.startswith('Drk') for m in a['actual_imports'])
for p in (D/'coverage-summary.json',D/'coverage-owned-axioms.json',Path(__file__)):pins[str(p)]=sha(p)
report={'status':'independent-source-and-builtin-axiom-review-passed','reviewer':'structural_review','unresolved':[], 'reviewed_files':dict(sorted(pins.items())), 'verified':{'owned_count':len(rows),'theorem_count':sum(r['is_theorem'] for r in rows),'axiom_distribution':dict(c),'strict_builds':['coverage-3','coverage-axioms-1'],'all_recorded_current_pins_rehashed':True}, 'findings':['Cayley denominator and numerator are nonzero by their imaginary coordinates; conjugation gives the unit-phase identity. The separate one-minus-phase denominator is proved nonzero before real recovery.','The recovery formula r = I*(1+u)/(1-u) is algebraically correct and constructs each real coordinate using one existing Cayley phase. Real and imaginary coordinate synthesis then gives arbitrary existing complex z.','The closure theorem explicitly assumes a predicate closed under one, negation, addition, multiplication and inverse and containing the entire unit-phase family. It does not classify an arbitrary datum or derive the complex carrier or phase family.','Collector selects every declaration by actual compiled module ownership, includes generated theorem helpers, rejects owned axioms and custom/sorry axes, and records Lean builtin collectAxioms for all 26 owners.','Explicit Mathlib dependency is verified; no Drk module imports. The 24 theorem count includes generated helpers and is not a count of 24 separately stated mathematical propositions.','Strict selected proof/inventory source snapshots, primary artifacts, logs, compiler and recorded direct-import/sidecar files match. This is a bounded builtin axiom inventory, not a full TYPE/BODY graph or transitive import-forest audit.'], 'no_rebuild_or_source_change':True}
out=D/'reviews/structural-coverage-independent-review.json';out.write_text(json.dumps(report,indent=2)+'\n');print(out);print(sha(out));print(dict(c));print('pins',len(pins))
