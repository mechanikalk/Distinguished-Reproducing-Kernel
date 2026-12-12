from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parents[1];R=D.parents[2]
def path(p):
 p=Path(p);return p if p.is_absolute() else R/p
def sha(p):return hashlib.sha256(path(p).read_bytes()).hexdigest()
pins={};cohort=[]
selected=[('NativeVerifiedExecutionMembership','0002'),('NativePositiveSectionMeaning','0003'),('NativePositiveExecutionMembers','0004'),('NativePositiveMembershipTransport','0001'),('NativeInverseExecutionMembers','0001'),('PositiveMembershipAxioms','0002'),('PositiveAdditionalAxioms','0001')]
for m,a in selected:
 p=D/'builds'/m/a;r=json.loads((p/'result.json').read_text());i=json.loads((p/'inputs.json').read_text());s=D/(m+'.lean');o=s.with_suffix('.olean')
 assert r['status']=='passed' and r['exit_code']==0 and r['inputs_unchanged']
 assert sha(s)==r['source_sha256']==i['source_sha256']==sha(i['source_snapshot'])
 assert sha(o)==r['artifact_sha256']==sha(r['artifact'])
 assert sha(p/'inputs.json')==r['inputs_sha256'] and sha(p/'output.log')==r['output_log_sha256']
 assert sha(i['command'][0])==i['compiler_sha256'];assert '-DwarningAsError=true' in i['command'] and '-i' not in i['command'] and '-c' not in i['command']
 for q,h in r['dependencies'].items():assert sha(q)==h; pins[str(path(q))]=h
 for q in [s,o,p/'result.json',p/'inputs.json',p/'output.log',path(i['source_snapshot']),path(r['artifact']),path(i['command'][0])]:pins[str(q)]=sha(q)
 cohort.append({'module':m,'selected_build':str(p/'result.json'),'source_sha256':sha(s),'artifact_sha256':sha(o)})
counts={};names=set()
for f,mods in [('owned-axioms.json',{m for m,_ in selected[:3]}),('additional-owned-axioms.json',{m for m,_ in selected[3:5]})]:
 p=D/f;a=json.loads(p.read_text());rows=a['rows'];assert a['status']=='passed'
 assert len(rows)==len({r['name'] for r in rows})==a['owned_count'];assert sum(r['is_theorem'] for r in rows)==a['theorem_count']
 assert not names.intersection(r['name'] for r in rows);names.update(r['name'] for r in rows)
 assert all(set(r['axioms'])<={'Classical.choice','Quot.sound','propext'} for r in rows)
 assert mods<=set(a['actual_imports']) and any(m.startswith('Mathlib') for m in a['actual_imports']) and any(m.startswith('Drk') for m in a['actual_imports'])
 counts[f]={'owned_count':a['owned_count'],'theorem_count':a['theorem_count'],'axiom_distribution':dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows))};pins[str(p)]=sha(p)
for p in [D/'build_legacy.py',D.parent/'run_lean.py',Path(__file__)]:pins[str(p)]=sha(p)
report={'status':'independent-source-strict-build-and-owned-axiom-review-passed','reviewer':'structural_review','unresolved':[],'cohort':cohort,'inventories':counts,'total_owned_count':sum(v['owned_count'] for v in counts.values()),'total_theorem_count':sum(v['theorem_count'] for v in counts.values()),'reviewed_files':dict(sorted(pins.items())),'findings':['VerifiedChecker carries an explicit soundness theorem for its numeric check. fromRules derives this from actual proof/formula decoding and generic Boolean checker soundness; no membership conclusion is assumed.','Member retains the original executionDatum, packet, source states, content cells, successor and orbit. The legacy instance recovers old membership by definitional equality. Admissibility remains explicit in individual member/history theorems.','The two new positive laws are proved for any existing faithful ComplexInterpretation, then specialized to the actual scalar-section interpretation. This route explicitly retains Mathlib, the complex carrier and original datum background. It does not reconstruct these from an axiom-free primitive.','The three Foundation constructors select fully checked proof codes; they do not introduce inference rules. Existing positive-code acceptance supplies actual raw-tree checks.','Source existence for the named members is obtained from original datum.nonempty. All five named positive/inverse certificates share one original admitted source; no additional caller-supplied source-existence premise appears in the existence theorem.','Arbitrary old accepted proofs are decoded, fully mapped using embedOld and reencoded under the stronger codec. Formula/source/registers are retained; the proof code may change. The theorem claims inclusion, not equality of checker strength.','Inverse and uniqueness sentences keep their nonzero guards. These proof trees use the old rules through conservative embeddings; the two wrapper theorems consume actual inverse_code_accepted/unique_code_accepted.','Both inventory collectors select exact compiled module owners, include generated helpers, and allow only the measured standard axioms. No full TYPE/BODY graph, provider-route or transitive import-sidecar audit is claimed here.','All selected current source/snapshot/artifact/compiler/direct-primary-dependency/log/result pins rehashed. Previous failed attempts remain; no module was rebuilt or edited by this review.'],'scope_limits':['The old fixed checker is not asserted to accept the new positive laws. Stronger acceptance is explicitly under positiveChecker.','Mathematical and generated theorem counts are not interchangeable; these counts include generated record and inductive helpers.','This is a bounded source/strict-build/builtin-axiom review. Legacy full complex semantics and source datum proofs remain dependencies.'],'no_source_change_or_recompile':True}
p=D/'reviews/structural-independent-review.json';p.write_text(json.dumps(report,indent=2)+'\n');print(p);print(sha(p));print(json.dumps(counts));print('bound files',len(pins))
