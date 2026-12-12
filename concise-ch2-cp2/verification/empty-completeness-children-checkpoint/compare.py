from pathlib import Path
import json,hashlib
p=Path(__file__).parent
def sha(q):return hashlib.sha256(q.read_bytes()).hexdigest()
a={r['name']:r for r in json.loads((p/'baseline-owned-types-bodies.json').read_text())}
b={r['name']:r for r in json.loads((p/'candidate-owned-types-bodies.json').read_text())}
target='Concise.ConstructiveCompleteness.children_from_derivations'
assert len(a)==len(b)==10 and a.keys()==b.keys()
differences={}
for n,old in a.items():
 for k in ['type','universes','kind','body']:
  if old[k]!=b[n][k]:differences.setdefault(n,[]).append(k)
assert differences=={target:['body']},differences
owned=json.loads((p/'owned-axioms.json').read_text());rows={r['name']:r for r in owned}
baseline=json.loads(Path('/private/tmp/CH2DomainFrameBaseline/verification/concise-dependencies.json').read_text())
oldaxes={r['name']:r['axioms'] for r in baseline['declarations'] if r['module']=='Concise.ConstructiveCompleteness'}
assert oldaxes.keys()==rows.keys()
axiom_changes={n:{'old':oldaxes[n],'new':r['axioms']} for n,r in rows.items() if set(oldaxes[n])!=set(r['axioms'])}
assert axiom_changes=={target:{'old':oldaxes[target],'new':[]}} and set(oldaxes[target])=={'propext','Quot.sound'}
result={'status':'passed','candidate_source_sha256':sha(p/'Concise/ConstructiveCompleteness.lean'),
 'owned_count':10,'all_old_types_universes_kinds_raw_exact':10,'all_other_raw_bodies_exact':9,
 'only_changed_body':target,'axiom_changes':axiom_changes,'normalization':'none; exact raw Expr reprStr, universe lists and kind strings',
 'baseline_raw_export_sha256':sha(p/'baseline-owned-types-bodies.json'),'candidate_raw_export_sha256':sha(p/'candidate-owned-types-bodies.json')}
(p/'preservation.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
