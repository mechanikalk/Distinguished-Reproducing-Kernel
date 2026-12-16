"""Bounded independent raw Code3 review; no compilation or audited-file changes."""
from pathlib import Path
from collections import Counter
import hashlib, json, re
A = Path(__file__).resolve().parent.parent
D = A.parent
J = D.parent
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
out = A / 'reviews/structural-review.json'
assert not out.exists()
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
summary = read(A / 'summary.json')
result = read(A / 'result.json')
inputs = read(A / 'inputs.json')
prep = read(A / 'preparation.json')
cohort = read(A / 'source-cohort.json')
assert summary['status'] == result['status'] == 'passed' and result['exit_code'] == 0
assert result['inputs_sha256'] == sha(A / 'inputs.json')
assert summary['audit_result_sha256'] == sha(A / 'result.json')
for flag in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound']:
    assert result[flag]
assert not result['mathlib_or_drk_modules']
for p, h in inputs['files'].items(): assert sha(p) == h, p
for name, item in prep['source_origins'].items():
    assert sha(item['path']) == sha(item['copy']) == item['sha256'], name
for module, pair in cohort.items():
    for ext, expected in pair.items():
        assert sha(A / 'imports' / (module + ext)) == expected
build = Path(prep['code_build'])
br = read(build / 'result.json')
bp = read(build / 'inputs.json')
assert br['exit_code'] == 0 and br['bound_inputs_unchanged']
assert br['inputs_sha256'] == sha(build / 'inputs.json')
assert prep['code_build_result_sha256'] == sha(build / 'result.json')
for p, h in bp.items(): assert sha(p) == h, p
for p in build.iterdir():
    if p.is_file(): assert sha(p) == sha(A / 'source-builds' / build.name / p.name), p
assert br['source_sha256'] == sha(D / 'NativeJointSpecificationCode.lean') == sha(build / 'source.lean')
assert br['artifact_sha256'] == sha(D / 'NativeJointSpecificationCode.olean')
assert sha(build / 'helper.py') in {h for p,h in bp.items() if p.endswith('.py')}
actual = read(A / 'imported-modules.json')
resolved = read(A / 'resolved-import-artifacts.json')
assert not resolved['missing']
rr = {r['module']:r for r in resolved['rows']}
assert len(actual) == len(set(actual)) == 2130 and set(actual) == set(rr)
assert not any(n.startswith(('Mathlib','Drk')) for n in actual)
for name in actual:
    rel = Path(name.replace('.','/') + '.olean')
    artifact = next(p / rel for p in [A / 'imports', L / 'lib/lean'] if (p / rel).is_file())
    assert rr[name]['artifact'] == str(artifact)
    assert rr[name]['sha256'] == inputs['files'][str(artifact)] == sha(artifact)

raw = read(A / 'full-graph.json')
g = {r['name']:r for r in raw}
assert len(g) == len(raw) == 39106
edges = {n:set(r['dependencies']) | set(r['type_references']) | set(r['body_references']) for n,r in g.items()}
assert all(e <= g.keys() for e in edges.values())
assert all(r['kind'] != 'missing' for r in raw)
assert all(edges[n] == set(r['dependencies']) for n,r in g.items())
assert not any(r['module'].startswith(('Mathlib','Drk')) for r in raw)
axes = {n for n,r in g.items() if r['kind'] == 'axiom'}
assert axes == {'propext','Quot.sound'}
owned = {r['name']:r for r in read(A / 'owned-axioms.json')['rows']}
assert len(owned) == 26
assert set(owned) == set(read(A / 'compiled-inventory.json'))
assert set(owned) == {n for n,r in g.items() if r['module'] in prep['modules']}
cache = {}
def closure(n):
    if n not in cache:
        seen, todo = set(), [n]
        while todo:
            q = todo.pop()
            if q not in seen: seen.add(q); todo.extend(edges[q] - seen)
        cache[n] = seen
    return cache[n]
for n,row in owned.items():
    assert row['equal'] and set(row['builtin_axioms']) == set(row['memoized_axioms']) == closure(n) & axes
distribution = dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in owned.values()))
assert distribution == summary['axiom_distribution'] == {'[]':20,'Quot.sound,propext':5,'propext':1}
assert sum(r['kind'] == 'theorem' for r in owned.values()) == 11
P = 'Concise.NativeJointSpecification'
C = P + 'Code.'
CC = 'Concise.NativeJointCompositionalCertificate.'
literal = P + 'Literal.certificate'
direct = P + 'StructuralAccepted.accepted'
bridge = P + 'StructuralAccepted.boolean_accepted'
accepted = P + 'Certificate.accepted'
checks = {CC + 'cAccepted' + str(i) for i in range(569)}
assert checks <= g.keys()
for n in [direct,C+'code_accepted_structural']:
    assert not closure(n) & axes
    assert checks <= closure(n)
    assert {literal,CC+'accepted',CC+'exact_raw_certificate'} <= closure(n)
assert C + 'structuralRawCheck_encode' in g[C + 'code_accepted_structural']['body_references']
assert direct in g[C + 'code_accepted_structural']['body_references']
assert not closure(C + 'structuralRawCheck_encode') & axes
assert not {literal,direct,bridge,accepted,C+'proofCode'} & closure(C + 'structuralRawCheck_encode')
for n in [bridge,accepted,C+'code_accepted',C+'code_accepted_original',C+'structuralCheckCode_eq_checkCode']:
    assert closure(n) & axes == axes
assert closure(C+'decoded_of_accepted') & axes == {'propext'}
for suffix in ['decoded_of_accepted','structuralCheckCode_eq_checkCode']:
    assert not {literal,direct,bridge,accepted,C+'proofCode'} & closure(C+suffix)
assert not any(re.fullmatch(re.escape(CC)+r'cAccepted\d+',n) or n.endswith('.accepted') for n in closure(literal))
routes = read(A / 'routes.json')
for n,r in routes.items():
    assert set(r['required_present']) <= closure(n)
    assert set(r['axioms']) == closure(n) & axes
    assert r['dependency_count'] == len(closure(n))
source_names = ['NativeJointSpecificationCode','NativeJointSpecificationCertificate','NativeJointSpecificationStructuralAccepted']
for n in source_names:
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',(D / (n+'.lean')).read_text())

evidence = [A/n for n in ['summary.json','result.json','inputs.json','preparation.json','source-cohort.json',
            'Audit.lean','prepare.py','run.py','check_routes.py','full-graph.json','owned-axioms.json',
            'owned-expression-fingerprints.json','compiled-inventory.json','routes.json',
            'resolved-import-artifacts.json','imported-modules.json','output.log']]
evidence += [build/n for n in ['result.json','inputs.json','source.lean','helper.py','compile.log']]
evidence += [D/(n+ext) for n in source_names for ext in ['.lean','.olean']]
evidence += [Path(__file__)]
report = {
    'status':'passed','reviewer':'/root/structural_review','unresolved':[],
    'scope':'Independent read-only source, primary-artifact binding, compiled ownership, full TYPE/BODY graph and route review of final raw Code3. No compile or new mathematical experiment.',
    'source_findings':[
        'StructuralAccepted.accepted refers to actual compositional acceptance of the exact original literal certificate and unchanged whole sentence, using original combined/finite rules.',
        'Code3 defines exact encodings of the sentence and proof. Its generic structuralRawCheck_encode theorem first proves both codec roundtrips for arbitrary input proofs/formulas. code_accepted_structural then instantiates that theorem and actual direct structural acceptance; no gigantic numeral materialization or fresh full normalization is claimed.',
        'Formula and proof decoding theorems have empty axiom closures. Direct raw acceptance and direct encoded structural acceptance both have empty axiom closures and reach all 569 compositional node checks.',
        'Boolean/original-checker acceptance and structural-to-Boolean equivalence retain propext and Quot.sound. decoded_of_accepted retains propext. Generic decoding/equivalence theorems do not depend on the fixed proof or acceptance.',
        'The literal certificate is data only and has no acceptance supplier in its closure. No new target rule, axiom, sorry or native_decide is introduced.'
    ],
    'verified':{'audit_input_files':len(inputs['files']),'strict_build_pins':len(bp),'private_source_artifact_pairs':len(prep['source_origins'])//2,
                'actual_primary_imports':len(actual),'owned_declarations':len(owned),'owned_theorems':11,
                'graph_nodes':len(g),'unique_union_edges':sum(map(len,edges.values())),
                'missing_nodes':0,'omitted_type_body_edges':0,'axiom_distribution':distribution,
                'routes_verified':len(routes),'direct_raw_and_structural_numeric_axioms':[],
                'Mathlib_or_Drk_imports_or_owned_closure_nodes':0},
    'artifact_binding_limitation':'The runner pins primary .olean artifacts (including the toolchain primary artifacts), not all .olean.private/.olean.server/.ir/.ilean sidecars or their absence. This review therefore does not claim a sidecar-complete frozen import cohort. It verifies the exact primary-artifact scope the runner states; no further audit run is undertaken here.',
    'foundation_limit':'Empty axiom closure of certificate checking is a computation result in the existing Lean syntax/checker. It does not derive the arithmetic or logical primitives, establish the datum without imported foundations, or remove the separately audited semantic ComplexInterpretation/source-admission assumptions.',
    'reviewed_sha256':{str(p):sha(p) for p in evidence},
    'writes':'Only this helper and report under final-raw-audit-2/reviews; compiled modules and audit outputs unchanged.'
}
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'passed','report':str(out),'sha256':sha(out),'verified':report['verified']},indent=2))
