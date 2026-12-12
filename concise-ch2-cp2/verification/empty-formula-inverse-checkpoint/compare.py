import json,hashlib
from pathlib import Path
p=Path(__file__).parent
read=lambda n:json.loads((p/n).read_text())
raw={r['normalized_name']:r for r in read('RawExport.json')}
new={r['normalized_name']:r for r in read('CandidateExport.json')}
old={r['normalized_name']:r for r in read('BaselineExport.json')}
assert len(raw)==61 and len(new)==60 and len(old)==58
omitted=set(raw)-set(new)
assert omitted=={'Nat.sqrt.eq_1'},omitted
assert not set(new)-set(raw)
intentional={'Concise.ConstructiveRoundtrip.sqrt_lower','Concise.ConstructiveRoundtrip.sqrt_upper_of_initial'}
rows=[]
for n,b in sorted(new.items()):
 a=raw[n]
 same={k:a[k]==b[k] for k in ['type','value','universes','kind','axioms']}
 assert all(v for k,v in same.items() if k!='value'),(n,same)
 assert b['axioms']==[],n
 assert same['value'] or n in intentional,(n,same)
 rows.append(dict(name=n,raw_owner=a['owner'],candidate_owner=b['owner'],**same,body_change_reason='Definitional delta replaces generated Nat.sqrt equation rewrite.' if n in intentional else None))
public=set(old)&set(new)
assert len(public)==20
publicrows=[]
for n in sorted(public):
 a,b=old[n],new[n]
 assert a['type']==b['type'] and a['universes']==b['universes'] and a['kind']==b['kind'],n
 publicrows.append(dict(name=n,type_preserved=True,universes_preserved=True,old_axioms=a['axioms'],new_axioms=b['axioms']))
removed=set(old)-set(new)
guard=read('compiled-caller-guard.json')
assert removed==set(guard['removed_generated_helpers']) and guard['outside_calls_to_removed']==0
(p/'preservation.json').write_text(json.dumps(dict(status='passed',normalization='Explicit namespace substitution; drops Expr metadata and bound-variable names only; retains binder info, levels, dependent-let data, and full expression structure. This is not unstripped raw Expr identity.',raw_declaration_count=61,candidate_owned_count=60,all_source_types_preserved=60,exact_source_bodies=sum(x['value'] for x in rows),intentional_body_changes=sorted(intentional),omitted_raw_global_declarations=sorted(omitted),old_owned_count=58,old_public_types_preserved=20,removed_old_generated_count=38,source_preservation=rows,old_public_preservation=publicrows,caller_guard=guard),indent=2)+'\n')
print('PASS: 60 source types, 58 exact bodies + 2 delta changes, 20 old public types; 38 removed helpers have no outside callers.')
