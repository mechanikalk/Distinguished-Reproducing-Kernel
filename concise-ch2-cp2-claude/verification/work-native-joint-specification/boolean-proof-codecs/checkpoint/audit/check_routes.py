from pathlib import Path
from collections import Counter
import hashlib,json,re
A=Path(__file__).resolve().parent;D=A.parent
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['mathlib_or_drk_modules']==[]
assert r['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in r['command']
assert all(r[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound'])
raw=read(A/'full-graph.json');g={r['name']:r for r in raw};assert len(raw)==len(g)==1170
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()}
assert all(ds<=g.keys() for ds in edges.values()) and all(r['kind']!='missing' for r in raw)
rows=read(A/'owned-axioms.json')['rows'];owners={r['name']:r for r in rows}
mods={'NativeJointBooleanProofCodecs','NativeJointBooleanProofCodecChecks'}
assert len(rows)==len(owners)==15 and set(owners)==set(read(A/'compiled-inventory.json'))
assert set(owners)=={n for n,r in g.items() if r['module'] in mods}
ax={n for n,r in g.items() if r['kind']=='axiom'};assert ax<={'propext','Quot.sound'}
def closure(n):
    seen=set();todo=[n]
    while todo:
        m=todo.pop()
        if m not in seen:seen.add(m);todo.extend(edges[m])
    return seen
cs={n:closure(n) for n in owners};gates={}
for n,r in owners.items():
    seen=cs[n];measured=ax&seen
    assert measured==set(r['builtin_axioms'])==set(r['memoized_axioms']) and r['equal']
    assert not {'Concise.NativeJointExtensible.check','Concise.NativeJointExtensible.checkTyped','Concise.NativeJointExtendedCodecs.rawCheck'}&seen
    assert not any(g[m]['module'].startswith(('Drk','Mathlib')) or any(t in g[m]['module'] for t in ['Certificate','ComplexRules','ScalarReflection','Countermodel','NativeJointSentence']) for m in seen)
    gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(measured),'full_dependency_count':len(seen),'old_checker_absent':True,'target_mathlib_drk_absent':True}
N='Concise.NativeJointBooleanProofCodecs.';E='Concise.NativeJointExtendedCodecs.';C='Concise.NativeJointCodecs.';B='Concise.NativeJointBooleanChecker.'
spec={
 N+'rawCheck':{'required':[E+'decodeProof',C+'decodeFormula',B+'check'],'direct_body':[E+'decodeProof',C+'decodeFormula']},
 N+'rawCheck_encode':{'required':[E+'decodeProof_encode',C+'decodeFormula_encode',B+'check']},
 N+'rawCheck_decoded':{'required':[N+'rawCheck',E+'decodeProof',C+'decodeFormula',B+'check']},
 N+'rawCheck_sound':{'required':[N+'rawCheck_decoded',B+'check_sound',B+'checkTyped_derivation'],'direct_body':[N+'rawCheck_decoded',B+'check_sound']},
}
tests=re.findall(r'^theorem (\w+)',(D/'NativeJointBooleanProofCodecChecks.lean').read_text(),re.M);assert len(tests)==9
for n in tests:spec['Concise.NativeJointBooleanProofCodecChecks.'+n]={'required':[N+'rawCheck'],'empty_axioms_required':True}
routes={}
for n,s in spec.items():
    assert set(s['required'])<=cs[n],(n,s)
    assert set(s.get('direct_body',[]))<=set(g[n]['body_references']),n
    assert not s.get('empty_axioms_required',False) or not gates[n]['axioms']
    if n.startswith(N):assert not any(g[m]['module']=='NativeJointBooleanProofCodecChecks' for m in cs[n])
    routes[n]={**s,**gates[n]}
summary={'status':'passed','source_cohort_sha256':sha(D/'source-cohort.json'),'audit_result_sha256':sha(A/'result.json'),'modules':2,'owned_count':15,'owned_theorems':12,'full_graph_nodes':1170,'all_owned_routes':15,'selected_routes':13,'kernel_tests':8,'generic_acceptance_transfer_theorems':1,'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rows)),'actual_imported_modules':2069,'scope':'Exact existing extended numeral codecs paired with sound Boolean checker; both codes must decode and the actual proof must check. Every new owner excludes old proof-building checker evaluation, target certificates, Mathlib and Drk. Generic RuleSound remains explicit; no joint certificate/member or foundational closure supplied here.','main_written':False,'original_written':False}
for f,o in [('route-specs.json',spec),('all-owned-route-gates.json',gates),('routes.json',routes),('summary.json',summary)]:
    (A/f).write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(summary))
