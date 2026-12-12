"""Independent read-only review of the completed operator certificate audit."""
from pathlib import Path
from collections import Counter
import hashlib,json
H=Path(__file__).resolve().parent;D=H.parent;A=D/'audit';OUT=H/'structural-audit-review.json'
assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
source_review=H/'structural-source-review.json'
assert sha(source_review)=='2eddc056a14f5904981f8a9a0609a75379fa4b2fb6979364729e069d1fa72bac'
sr=read(source_review);assert sr['status']=='passed' and not sr['unresolved']
for p,h in sr['reviewed_files'].items():assert sha(p)==h,p
r=read(A/'result.json');inp=read(A/'inputs.json');summary=read(A/'summary.json')
assert r['status']==summary['status']=='passed' and r['exit_code']==0
assert r['inputs_sha256']==sha(A/'inputs.json') and summary['audit_result_sha256']==sha(A/'result.json')
for f in ['bound_sources_artifacts_unchanged','all_actual_import_artifacts_bound','all_import_sidecars_presence_and_hashes_unchanged']:assert r[f]
for p,h in inp['files'].items():assert sha(p)==h,p
assert r['command']==inp['command']==[inp['command'][0],'-DwarningAsError=true','-s','65536',str(A/'Audit.lean')]
sidecars=read(A/'import-sidecars.json');sm={(v['artifact'],v['path']):v for v in sidecars}
primaries={p for p in inp['files'] if p.endswith('.olean')}
expected={(p,str(Path(p).with_suffix(e))) for p in primaries for e in ['.olean.private','.olean.server','.ilean','.ir']}
assert len(sm)==len(sidecars)==len(expected) and sm.keys()==expected
for v in sidecars:
    p=Path(v['path']);assert p.is_file()==v['exists']
    if v['exists']:assert sha(p)==v['sha256']==inp['files'][str(p)]
    else:assert str(p) not in inp['files'] and 'sha256' not in v
actual=read(A/'imported-modules.json');resolved=read(A/'resolved-import-artifacts.json')
assert len(actual)==len(set(actual))==5348 and not resolved['missing']
rows={v['module']:v for v in resolved['rows']};assert set(rows)==set(actual)
roots=[Path(p) for p in inp['LEAN_PATH'].split(':')]
assert not any('/physics/fpl/v2' in str(p) for p in roots)
for name in actual:
    rel=Path(name.replace('.','/')+'.olean');p=next(h/rel for h in roots if (h/rel).is_file())
    assert str(p)==rows[name]['artifact'] and sha(p)==rows[name]['sha256']==inp['files'][str(p)]
paths={v['artifact'] for v in rows.values()};actual_sidecars=[v for v in sidecars if v['artifact'] in paths]
assert len(actual_sidecars)==4*len(actual)
assert sum(v['exists'] for v in actual_sidecars)==r['actual_import_sidecar_present_count']==21272
assert sum(not v['exists'] for v in actual_sidecars)==r['actual_import_sidecar_absent_count']==120
raw_graph=read(A/'full-graph.json');g={v['name']:v for v in raw_graph}
assert len(g)==len(raw_graph)==15223
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v['kind']!='missing' for v in raw_graph)
assert all(es<=g.keys() for es in edges.values())
assert all(edges[n]==set(v['dependencies']) for n,v in g.items())
assert sum(map(len,edges.values()))==238653
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Classical.choice','Quot.sound'}
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
modules={'NativeJointOperatorCertificate','NativeJointOperatorMeaning'}
assert len(owned)==19 and sum(v['kind']=='theorem' for v in owned.values())==7
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in modules}
cache={}
def closure(n):
    if n not in cache:
        seen,todo=set(),[n]
        while todo:
            v=todo.pop()
            if v not in seen:seen.add(v);todo.extend(edges[v]-seen)
        cache[n]=seen
    return cache[n]
R='Concise.NativeJointOperatorCertificate.';M='Concise.NativeJointOperatorMeaning.'
owned_results={}
for n,v in owned.items():
    c=closure(n);ax=c&axes
    assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==ax
    assert not any(g[q]['module'].startswith(('Drk','NativeJointSpecification')) for q in c)
    if v['module']=='NativeJointOperatorCertificate':
        assert not ax and not any(g[q]['module'].startswith('Mathlib') for q in c)
        assert not any(q.endswith(('.accepted','.add_accepted')) and q!=n for q in c)
    owned_results[n]={'kind':v['kind'],'axioms':sorted(ax),'closure_size':len(c)}
assert dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values()))=={'[]':17,'Classical.choice,Quot.sound,propext':2}
required={
 R+'certificate':{R+'witness',R+'squareCoordinate',R+'addCoordinate','Concise.NativeJointQuarterTurnCertificate.reflectNormalized'},
 R+'accepted':{R+'certificate',R+'sentence','Concise.NativeJointCombinedCore.check'},
 M+'sentence_meaning':{R+'sentence',M+'Full'},
 M+'exists_of_accepted':{M+'sentence_meaning','Concise.NativeJointExtensible.check_sound','Concise.NativeJointAdjointCertificateMeaning.rules_sound'},
 M+'exists_operator':{M+'exists_of_accepted',R+'accepted',R+'certificate'}}
routes=read(A/'routes.json');assert set(routes)==set(required)
for n,wanted in required.items():
    c=closure(n);assert wanted<=c
    assert set(routes[n]['required_present'])==wanted and routes[n]['dependency_count']==len(c)
    assert set(routes[n]['axioms'])==c&axes
for n in [M+'exists_of_accepted',M+'sentence_meaning']:
    assert not any(q.rsplit('.',1)[-1] in {'accepted','add_accepted','certificate','exists_operator','full'} for q in closure(n))
for n in owned:
    assert not {'Concise.NativeJointQuarterTurnCertificate.accepted','Concise.NativeJointQuarterTurnCertificate.add_accepted',
                'Concise.NativeJointCompanionCertificate.accepted'}&closure(n)
for n in [M+'exists_of_accepted',M+'exists_operator']:
    assert 'Concise.NativeJointScalarReflectionSemantics.ComplexInterpretation' in g[n]['type_references']
    assert closure(n)&axes==axes
assert summary['owned_count']==19 and summary['selected_routes']==5 and summary['complete_union_edges']==238653
files=[source_review,Path(__file__),*[A/n for n in ['result.json','inputs.json','summary.json','run.py','Audit.lean',
       'check_routes.py','routes.json','full-graph.json','owned-axioms.json','compiled-inventory.json',
       'owned-expression-fingerprints.json','imported-modules.json','resolved-import-artifacts.json','import-sidecars.json','output.log']]]
report={'status':'independent-audit-review-passed','reviewer':'/root/structural_review','unresolved':[],
 'source_review':{'path':str(source_review),'sha256':sha(source_review)},
 'verified':{'audit_input_files_rehashed':len(inp['files']),'actual_primary_imports_re_resolved':len(actual),
             'all_visible_sidecar_locations_checked':len(sidecars),'actual_present_sidecars_rehashed':21272,
             'actual_absent_sidecars_rechecked':120,'owned_declarations':19,'owned_theorems':7,
             'graph_nodes':15223,'complete_union_edges':238653,'omitted_type_body_edges':0,'missing_nodes':0,
             'axiom_distribution':{'[]':17,'Classical.choice,Quot.sound,propext':2},'selected_routes':5},
 'owners':owned_results,
 'dependency_findings':['All raw owners are AX[] and have no Mathlib or Drk dependency. Their acceptance does not use any earlier accepted target theorem.',
   'The whole owned closure has no Drk or fixed whole-specification provider. The generic sentence-meaning and arbitrary accepted-proof boundaries contain no fixed certificate or acceptance provider.',
   'Exactly exists_of_accepted and exists_operator retain the three standard axioms and an explicit ComplexInterpretation. The fixed result reaches the actual new certificate and accepted proof through the arbitrary boundary.'],
 'collector_and_runner_review':'Exact two-module ownership, full type/body/inductive graph including quotient primitive types, built-in versus memoized axiom comparison for every owner. All visible primary imports and four sidecar locations recorded before execution; hashes and absent locations rechecked after. Independent current resolution confirms complete coverage of the 5,348 actual imports.',
 'scope':'Closed current-calculus existence of an additive point operator squaring to point negation, with exact interpreted meaning under the supplied complex scalar model. The carrier is Point -> Point. No scalar-field, completeness, primitive datum or foundational discharge claim.',
 'reviewed_files':{str(p):sha(p) for p in files},'writes':'Only this review helper/report under operator-certificate/reviews. No proof, artifact, audit output or frozen joint package changed.'}
OUT.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'report':str(OUT),'sha256':sha(OUT),'verified':report['verified']},indent=2))
