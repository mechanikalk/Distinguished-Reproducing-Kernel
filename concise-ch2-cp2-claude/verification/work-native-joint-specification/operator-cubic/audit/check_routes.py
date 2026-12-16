from pathlib import Path
from collections import Counter
import hashlib, json
A=Path(__file__).resolve().parent
read=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json')
assert r['status']=='passed' and r['exit_code']==0
assert r['bound_files_unchanged'] and r['origin_files_unchanged'] and r['sidecars_unchanged']
assert r['all_imports_bound'] and not r['Mathlib_Drk_imports']
assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
for s in read(A/'sidecars.json'):
    p=Path(s['path']);assert p.is_file()==s['exists']
    if s['exists']:assert sha(p)==s['sha256']
rows=read(A/'full-graph.json');g={v['name']:v for v in rows}
assert len(g)==len(rows) and all(v['kind']!='missing' for v in rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(es<=g.keys() for es in edges.values())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module']=='NativeJointOperatorCubic'}
axioms={n for n,v in g.items() if v['kind']=='axiom'}
assert axioms<={'Quot.sound'}
def closure(n):
    seen=set();todo=[n]
    while todo:
        n=todo.pop()
        if n not in seen:seen.add(n);todo.extend(edges[n])
    return seen
for n,v in owned.items():
    c=closure(n)
    assert set(v['builtin_axioms'])==set(v['memoized_axioms'])==axioms&c
    assert not any(g[q]['module'].startswith(('Mathlib','Drk')) or g[q]['module'].endswith('Meaning') for q in c)
P='Concise.NativeJointOperatorCubic.'
routes={
    P+'interpretation':{'Concise.NativeJointOperatorScalarsQuotient.mul_comm','Concise.NativeJointOperatorScalarsQuotient.mul_add'},
    P+'power_action':{P+'iterate',P+'action_mul'},
    P+'imag_power_two':{'Concise.NativeJointOperatorScalarsQuotient.imag_square'},
    P+'compact_cubic':{'Concise.PolynomialSemanticsCore.cubic_certificate','Concise.CompactCubicCore.multiplication_normalizes',P+'interpretation'},
    P+'compact_cubic_action':{P+'compact_cubic',P+'power_action'},
}
records={}
for n,wanted in routes.items():
    c=closure(n);assert wanted<=c,(n,wanted-c)
    records[n]={'required_present':sorted(wanted),'axioms':sorted(axioms&c),'closure_nodes':len(c)}
summary={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),
    'graph_nodes':len(g),'union_edges':sum(map(len,edges.values())),'actual_imports':r['actual_imports'],
    'Mathlib_Drk_imports':[],'axiom_distribution':dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values())),
    'selected_routes':len(routes),'audit_result_sha256':sha(A/'result.json'),
    'scope':'Finite exponentiation and the existing exact compact cubic certificate interpreted in the derived operator quotient ring; powers act by repeated point composition.',
    'limits':['PointGroup and QuarterTurn are explicit inputs, not derived by this module.','No identification with the original complex scalar field or full geometric kernel is proved.','Nat recursion and Lean quotient foundations remain.','These new ring/power statements are Lean theorems; their full internal solution-membership encoding remains separate work.'],
    'main_written':False,'original_written':False}
for name,value in [('routes.json',records),('summary.json',summary)]:
    p=A/name;assert not p.exists();p.write_text(json.dumps(value,indent=2)+'\n')
print(json.dumps(summary,indent=2))
