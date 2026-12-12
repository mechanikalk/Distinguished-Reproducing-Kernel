from pathlib import Path
from collections import Counter
import hashlib
import json
import re

D=Path(__file__).resolve().parent;J=D.parent.parent;F=J/'finite';A=F/'audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
co=read(F/'source-cohort.json');prep=read(A/'preparation.json');run=read(A/'result.json');inp=read(A/'inputs.json')
assert sha(F/'source-cohort.json')=='af99063933ff685a86b40eb69c6a22e5e862c81518d311016d6e225442e0182e'
assert len(co['modules'])==3
reviewed={}
for row in co['modules']:
    s=F/(row['module']+'.lean');o=s.with_suffix('.olean');b=F/row['build']
    assert sha(s)==row['source_sha256'] and sha(o)==row['artifact_sha256']
    br=read(b/'result.json')
    assert sha(b/'result.json')==row['build_result_sha256']
    assert br['exit_code']==0 and br['bound_inputs_unchanged']
    assert '-DwarningAsError=true' in br['command']
    assert sha(b/'inputs.json')==br['inputs_sha256']
    assert br['source_sha256']==sha(s) and br['artifact_sha256']==sha(o)
    for p in [s,o,b/'result.json',b/'inputs.json']:reviewed[str(p)]=sha(p)
assert run['status']=='passed' and run['exit_code']==0
assert all(run[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound'])
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
assert run['mathlib_or_drk_modules']==[]
for p,h in inp['files'].items():assert sha(Path(p))==h,p
for rel,row in prep['source_origins'].items():
    assert sha(Path(row['path']))==row['sha256']==sha(A/'imports'/rel),rel
resolved=read(A/'resolved-import-artifacts.json');assert resolved['missing']==[]
leanlib=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean')
for row in resolved['rows']:
    rel=Path(row['module'].replace('.','/')+'.olean')
    actual=next((p for p in [A/'imports'/rel,leanlib/rel] if p.exists()),None)
    assert actual is not None and str(actual)==row['artifact']
    assert sha(actual)==row['sha256']==inp['files'][str(actual)]
assert len(resolved['rows'])==run['actual_imported_modules']==2059
assert not any(r['module'].startswith(('Mathlib','Drk')) for r in resolved['rows'])

raw=read(A/'full-graph.json');g={r['name']:r for r in raw}
assert len(g)==len(raw)==804
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()}
assert all(ds<=g.keys() for ds in edges.values())
assert all(r['kind']!='missing' for r in raw)
rows=read(A/'owned-axioms.json')['rows'];owners={r['name']:r for r in rows}
modules={r['module'] for r in co['modules']}
assert len(owners)==len(rows)==68
assert set(owners)==set(read(A/'compiled-inventory.json'))=={n for n,r in g.items() if r['module'] in modules}
assert sum(r['kind']=='theorem' for r in rows)==22
ax={n for n,r in g.items() if r['kind']=='axiom'}
assert ax<= {'propext','Quot.sound'}
def closure(n):
    seen=set();todo=[n]
    while todo:
        m=todo.pop()
        if m not in seen:seen.add(m);todo.extend(edges[m])
    return seen
closures={n:closure(n) for n in owners}
gates=read(A/'all-owned-route-gates.json');assert set(gates)==set(owners)
for n,r in owners.items():
    reached=closures[n];measured=ax&reached
    assert measured==set(r['builtin_axioms'])==set(r['memoized_axioms']) and r['equal']
    assert r['module']==g[n]['module'] and r['kind']==g[n]['kind']
    assert measured==set(gates[n]['axioms']) and len(reached)==gates[n]['full_dependency_count']
    assert not any(g[m]['module'].startswith(('Drk','Mathlib')) for m in reached)
    assert not any(any(w in g[m]['module'] for w in ['ScalarReflection','ComplexRules','Sentence','Certificate','Countermodel']) for m in reached)
spec=read(A/'route-specs.json');routes=read(A/'routes.json');assert len(spec)==len(routes)==20 and set(spec)==set(routes)
for n,s in spec.items():
    assert set(s['required'])<=closures[n]
    assert set(s['direct_body'])<=set(g[n]['body_references'])
    assert not s['empty_axioms_required'] or owners[n]['builtin_axioms']==[]
    assert routes[n]=={**s,**gates[n]}
checks=re.findall(r'^theorem (\w+)',(F/'NativeJointFiniteChecks.lean').read_text(),re.M)
assert len(checks)==12
assert all('Concise.NativeJointFiniteChecks.'+n in spec for n in checks)
for n in spec:
    if not n.startswith('Concise.NativeJointFiniteChecks.'):
        assert not any(g[m]['module']=='NativeJointFiniteChecks' for m in closures[n])
distribution=dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rows))
assert distribution=={'[]':63,'Quot.sound,propext':5}
summary=read(A/'summary.json')
assert summary['status']=='passed' and summary['owned_count']==68 and summary['selected_routes']==20
assert summary['axiom_distribution']==distribution
for n in ['Audit.lean','run.py','check_routes.py','inputs.json','result.json','preparation.json','full-graph.json','owned-axioms.json','compiled-inventory.json','resolved-import-artifacts.json','route-specs.json','routes.json','all-owned-route-gates.json','summary.json']:
    reviewed[str(A/n)]=sha(A/n)
reviewed[str(F/'source-cohort.json')]=sha(F/'source-cohort.json')
report={
 'status':'passed-independent-finite-source-auditor-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':reviewed,
 'bound_files_rehashed':len(inp['files']),'resolved_imports_rehashed':2059,
 'owned_count':68,'owned_theorems':22,'full_graph_nodes':804,'all_owned_routes':68,'selected_routes':20,'kernel_checks':12,'axiom_distribution':distribution,
 'source_checks':[
 'sumCongruence infers an implication with an explicit universal pointwise equality premise. The list induction preserves the exact right fold and uses congrArgTwo only; no additive laws are assumed.',
 'mapSubstitution replaces only the newest mapped element and preserves every outer variable. The generic capture-avoiding substitution theorem justifies nested binders. sumMap preserves mapping and right-fold order, supports a type-changing map, and uses no algebraic laws.',
 'Raw payloads elaborate the list in Gamma, its body in a::Gamma, and the result in the inferred b::Gamma, rejecting wrong types and free/out-of-scope terms. The payload contains no proposition/proof. The inference function can ignore Delta because its congruence conclusion retains the required premise.',
 'RuleSound and arbitrary-proof checked_sound are generic over every ScalarOps and arbitrary Index, including empty Index. They invoke the corresponding two soundness theorems and the generic logical checker, with no target formula opcode.',
 'The 12 strict kernel-computation probes cover retained/dropped premise, index sort, wrong list and result types, type-changing maps, nested capture avoidance/corruption, out-of-scope terms and an unjustified scalar normalization.',
 ],
 'auditor_checks':[
 'Actual environment module ownership includes all private/generated declarations; the full exported census exactly matches all68 queried owners.',
 'Direct collector includes types, bodies, opaque values, quotient types and inductive constructor edges. All68 builtin collectAxioms results equal both Lean memo results and the independently replayed full TYPE/BODY/dependency union.',
 'Strict runner binds a physical restricted import forest and toolchain artifacts. Actual module resolution and all bound files/source origins rehash exactly; no Mathlib/Drk module is imported.',
 'All68 owner gates and20 required/direct-body routes independently replayed. All generic roots avoid tests and target/scalar/geometry suppliers. Structural expression fingerprints are correctly not described as raw proof-preservation evidence.',
 ],
 'scope':'Source/soundness review plus independent evidence replay; no repeated Lean build or axiom sweep. The generic finite-list rules do not construct a whole joint certificate or eliminate Lean/complex foundations. Five semantic helper proofs use propext and Quot.sound, so no blanket AX[] claim.'}
out=D/'finite-rules-source-audit-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'review':str(out),'sha256':sha(out),'owned':68,'routes':20,'distribution':distribution}))
