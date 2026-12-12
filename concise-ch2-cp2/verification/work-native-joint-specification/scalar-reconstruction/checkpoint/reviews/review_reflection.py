"""Independent source/math and completed audit review of four new scalar modules."""
from pathlib import Path
from collections import Counter
import hashlib,json,re
H=Path(__file__).resolve().parent;D=H.parent;A=D/'reflection-audit';OUT=H/'structural-reflection-review.json'
assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
base=H/'root-four-module-review.json';assert sha(base)=='b2e2ff35d72595759b90b83e174d68924b12d0e43c0c80f3e42db157bb35ad03'
base_review=read(base);assert base_review['status']=='passed' and not base_review['unresolved']
for p,h in base_review['reviewed_files'].items():assert sha(p)==h,p
cohort_path=D/'source-cohort.json';cohort=read(cohort_path)
assert sha(cohort_path)=='a7f7cae8a8a4eccca78702de8b7650093fb7ee57bf029a7bb43da802d20de6c1'
assert len(cohort['modules'])==8
new_modules={'NativeJointOperatorReflectionCore':'reflection-core-build-2',
 'NativeJointOperatorReflectionQuotient':'reflection-quotient-build-1',
 'NativeJointOperatorReflectionMeaning':'reflection-meaning-build-2',
 'NativeJointOperatorFieldBoundary':'field-boundary-build-2'}
all_current_pins={};new_evidence=[];build_counts={};historical_unused_pin_drift=[]
for module,entry in cohort['modules'].items():
    s=Path(entry['source']);o=Path(entry['artifact']);B=D/entry['strict_build'];r=read(B/'result.json');i=read(B/'inputs.json')
    assert sha(s)==entry['source_sha256']==r['source_sha256']==sha(B/'source.lean')
    assert sha(o)==entry['artifact_sha256']==r['artifact_sha256']
    assert r['exit_code']==0 and r['bound_inputs_unchanged'] and sha(B/'result.json')==entry['strict_build_result_sha256']
    assert r['inputs_sha256']==sha(B/'inputs.json')
    for p,h in i['files'].items():
        if sha(p)!=h:
            assert module in {'NativeJointOperatorScalarsCore','NativeJointOperatorScalarsQuotient','NativeJointOperatorScalarsCounterexample'}
            assert p==str(D/'NativeJointOperatorScalarsMeaning.olean')
            assert h=='ae8fdf593a6edcdee8f6813619f60bfe68921c6550f5301e333d1bb2324cd80e'
            assert sha(p)=='9e48f353653ea7eb901daaca1d482459386cda74daa3fca4279580f6ffb16a16'
            # These builds catalogued visible artifacts more broadly than imports.
            pending=[module];seen=set();import_names=set()
            while pending:
                m=pending.pop()
                if m in seen:continue
                seen.add(m);src=D/(m+'.lean')
                if src.is_file():
                    for im in re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',src.read_text(),re.M):
                        import_names.add(im)
                        if (D/(im+'.lean')).is_file():pending.append(im)
            assert 'NativeJointOperatorScalarsMeaning' not in import_names
            assert import_names<= {'Init','NativeJointOperatorScalarsCore'}
            historical_unused_pin_drift.append({'module':module,'build':entry['strict_build'],
                'path':p,'historical_pin':h,'current_sha256':sha(p),
                'source_import_closure':sorted(import_names),'unused_visible_artifact':True})
            continue
        assert p not in all_current_pins or all_current_pins[p]==h,p
        all_current_pins[p]=h
    build_counts[module]=len(i['files'])
    if module in new_modules:
        assert entry['strict_build']==new_modules[module]
        assert not re.search(r'^\s*(axiom|sorry|admit)\b',s.read_text(),re.M)
        new_evidence += [s,o,*[p for p in B.iterdir() if p.is_file()]]
assert len(historical_unused_pin_drift)==3
for p,h in all_current_pins.items():assert sha(p)==h,p
result=read(A/'result.json');inputs=read(A/'inputs.json');summary=read(A/'summary.json')
assert result['status']==summary['status']=='passed' and result['exit_code']==0
assert result['inputs_sha256']==summary['audit_inputs_sha256']==sha(A/'inputs.json')
assert summary['audit_result_sha256']==sha(A/'result.json')
for f in ['all_bound_files_unchanged','sidecar_hashes_and_absences_unchanged','import_sets_equal']:assert result[f]
for p,h in inputs['files'].items():assert sha(p)==h,p
assert inputs['command']==[inputs['command'][0],'-DwarningAsError=true','-s','262144',str(A/'Audit.lean')]
actual=read(A/'imported-modules.json');probe=read(A/'probe-imports.json');resolved=read(A/'resolved-imports.json')
rr={v['module']:v for v in resolved};assert len(actual)==len(set(actual))==len(resolved)==5355
assert set(actual)==set(probe)==set(rr)
roots=[Path(p) for p in inputs['LEAN_PATH'].split(':')]+[Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean')]
assert not any('/physics/fpl/v2' in str(p) for p in roots)
expected={};source_missing=[]
for name in actual:
    rel=Path(name.replace('.','/')+'.olean');p=next(h/rel for h in roots if (h/rel).is_file())
    assert str(p)==rr[name]['artifact'] and sha(p)==rr[name]['sha256']==inputs['files'][str(p)]
    if 'source' in rr[name]:assert sha(rr[name]['source'])==rr[name]['source_sha256']==inputs['files'][rr[name]['source']]
    else:source_missing.append(name)
    for e in ['.olean.private','.olean.server','.ilean','.ir']:expected[(name,str(p.with_suffix(e)))]=e
sidecars=read(A/'import-sidecars.json');sm={(v['module'],v['path']):v for v in sidecars}
assert len(sm)==len(sidecars)==len(expected)==4*len(actual) and sm.keys()==expected.keys()
for v in sidecars:
    p=Path(v['path']);assert p.is_file()==v['exists']
    if v['exists']:assert sha(p)==v['sha256']==inputs['files'][str(p)]
    else:assert str(p) not in inputs['files'] and 'sha256' not in v
assert sum(v['exists'] for v in sidecars)==result['sidecar_present_count']==21272
assert sum(not v['exists'] for v in sidecars)==result['sidecar_absent_count']==148
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw)==15351
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v['kind']!='missing' for v in raw) and all(es<=g.keys() for es in edges.values())
assert all(edges[n]==set(v['dependencies']) for n,v in g.items()) and sum(map(len,edges.values()))==239998
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in new_modules}
assert len(owned)==56 and sum(v['kind']=='theorem' for v in owned.values())==33
cache={}
def closure(root):
    if root not in cache:
        seen,todo=set(),[root]
        while todo:
            q=todo.pop()
            if q not in seen:seen.add(q);todo.extend(edges[q]-seen)
        cache[root]=seen
    return cache[root]
owner_results={};module_axes={m:Counter() for m in new_modules}
for n,v in owned.items():
    c=closure(n);ax=axes&c
    assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==ax
    assert not any(g[q]['module'].startswith(('Drk','NativeJointSpecification','NativeJointCompositional')) for q in c)
    if v['module']!='NativeJointOperatorReflectionMeaning':
        assert not any(g[q]['module'].startswith('Mathlib') for q in c)
    if v['module']=='NativeJointOperatorReflectionCore':assert not ax
    if v['module']=='NativeJointOperatorReflectionQuotient':assert ax=={'Quot.sound'}
    module_axes[v['module']][','.join(sorted(ax)) or '[]']+=1
    owner_results[n]={'kind':v['kind'],'module':v['module'],'axioms':sorted(ax),'closure_size':len(c)}
assert module_axes['NativeJointOperatorReflectionCore']=={'[]':30}
assert module_axes['NativeJointOperatorReflectionQuotient']=={'Quot.sound':10}
assert module_axes['NativeJointOperatorReflectionMeaning']=={'[]':1,'Classical.choice,Quot.sound,propext':10}
assert module_axes['NativeJointOperatorFieldBoundary']=={'propext':3,'Quot.sound,propext':2}
P='Concise.NativeJointOperatorReflection';C=P+'Core.';Q=P+'Quotient.';M=P+'Meaning.';F='Concise.NativeJointOperatorFieldBoundary.'
required={
 C+'conjugate_respects':{C+'conjugate_action',C+'Reflection.anti_commute'},
 C+'conjugate_involutive':{C+'conjugate_action',C+'Reflection.involutive'},
 Q+'star':{C+'conjugate_respects'},Q+'star_action':{C+'conjugate_action'},
 Q+'star_involutive':{C+'conjugate_involutive'},Q+'star_mul':{C+'conjugate_mul',C+'conjugate_respects'},
 Q+'star_imag':{C+'conjugate_imag'},
 M+'actual_reflection_anticommutes':{M+'actualReflection',M+'pointReflection'},
 M+'operator_conjugate_action':{Q+'star_action',M+'actualReflection','Concise.NativeJointOperatorScalarsMeaning.actualQuarterTurn',
   'Concise.NativeJointQuarterTurnMeaning.square','Concise.NativeJointQuarterTurnMeaning.additive'},
 M+'operator_conjugate_imag':{Q+'star_imag',M+'actualReflection'},
 F+'quotient_two_has_no_inverse':{'Concise.NativeJointOperatorScalarsCounterexample.two_has_no_generated_inverse',
   'Concise.NativeJointOperatorScalarsCounterexample.doubling_has_no_right_inverse'},
 F+'nonzero_nonunit_exists':{F+'quotient_two_ne_zero',F+'quotient_two_has_no_inverse'}}
assert set(summary['routes'])==set(required)
for n,wanted in required.items():
    c=closure(n);v=summary['routes'][n]
    assert wanted<=c and set(v['required_present'])==wanted and v['dependency_count']==len(c)
    assert set(v['axioms'])==axes&c
for n in [M+'actualReflection',M+'canonicalReflection',M+'actual_reflection_anticommutes',M+'operatorConjugate',
          M+'operator_conjugate_action',M+'operator_conjugate_imag',M+'operator_conjugate_involutive']:
    assert 'Concise.NativeJointScalarReflectionSemantics.ComplexInterpretation' in g[n]['type_references']
failures=[]
for name in ['reflection-core-build-1','reflection-meaning-build-1','field-boundary-build-1']:
    B=D/name;r=read(B/'result.json');assert r['exit_code']==1 and r['bound_inputs_unchanged']
    assert r['source_sha256']==sha(B/'source.lean') and r['inputs_sha256']==sha(B/'inputs.json')
    failures.append({'attempt':name,'result_sha256':sha(B/'result.json'),'source_sha256':r['source_sha256']})
files=[base,cohort_path,Path(__file__),H/'failed-review-historical-pins-1/helper.py',H/'failed-review-historical-pins-1/result.json',H/'failed-review-log-name-2/helper.py',H/'failed-review-log-name-2/result.json',*new_evidence,*[A/n for n in ['result.json','inputs.json','summary.json','Audit.lean',
 'Probe.lean','run.py','check_routes.py','resolved-imports.json','import-sidecars.json','probe-imports.json','probe.log',
 'imported-modules.json','compiled-inventory.json','owned-expression-fingerprints.json','owned-axioms.json','full-graph.json','output.log']],
 *[D/n/f for n in ['reflection-core-build-1','reflection-meaning-build-1','field-boundary-build-1'] for f in ['result.json','source.lean','output.log','inputs.json']]]
report={'status':'independent-audit-review-passed','reviewer':'/root/structural_review','unresolved':[],
 'scope':'Independent source/math and all-owned audit review of the four new reflection/field-boundary modules. Earlier four-module source/audit review is inherited only through the separately rehashed root review. All eight current source/artifact/build identities verified; no proof build performed.',
 'base_four_module_review':{'path':str(base),'sha256':sha(base)},
 'source_math_findings':[
  'Reflection adds explicit point-map premises: additivity, involutivity and KJ=-JK. Scalar-word conjugation sends J to -J and preserves the generated ring constructors. Structural induction proves its action is K composed with A composed with K; the multiplication case cancels the intervening K squared.',
  'Equality of words is equality of their point actions. conjugate_respects transports that equality through K, so conjugation descends to the actual action quotient. Involution, zero/one, negation, addition, multiplication and conjugation of the imaginary generator are derived rather than supplied scalar-star axioms.',
  'The actual-model reflection is the exact pair map (x,y) -> (x,-y). Additivity/involutivity use the proved point-group laws; anticommutation with J_delta is proved using the explicit complex interpretation. The canonical phase-one bridge reaches the previous exact quarter-turn square/additivity proofs, and deliberately retains that model foundation.',
  'FieldBoundary lifts the explicit integer-lattice obstruction into the actual quotient. Two is nonzero by evaluation at (1,0). A purported quotient inverse reduces by quotient induction/exactness to a generated-word inverse, contradicted by the absence of any point-function right inverse to doubling.',
  'The countermodel establishes that the point-group and quarter-turn premises alone do not entail a field. It is not a second CH2/CP2 realization, a refutation of datum uniqueness, or a derivation of the primitive geometry. Reflection is an additional explicit point-map premise in the generic construction.'
 ],
 'verified':{'eight_current_source_artifact_build_identities':8,'historical_strict_input_counts':build_counts,
             'historical_unused_visible_artifact_pin_drift_count':3,
             'audit_input_files_rehashed':len(inputs['files']),'actual_primary_imports_re_resolved':5355,
             'import_source_bindings':5355-len(source_missing),'artifact_only_source_exceptions':source_missing,
             'sidecar_locations_checked':len(sidecars),'present_sidecars_rehashed':21272,'absent_sidecars_rechecked':148,
             'owned_declarations':56,'owned_theorems':33,'graph_nodes':15351,'complete_union_edges':239998,
             'missing_nodes':0,'omitted_type_body_edges':0,'selected_routes':12,
             'module_axiom_distributions':{m:dict(v) for m,v in module_axes.items()}},
 'owners':owner_results,
 'foundation_limit':'Point abelian-group laws and quarter-turn/reflection premises remain explicit. Quotient equality invokes Quot.sound; the actual complex bridge retains propext, Classical.choice and Quot.sound. No field division, completeness, removal of point laws or proof of an imaginary element in the original scalar syntax is claimed.',
 'preserved_failed_builds':failures,
 'preserved_review_log_name_failure':'failed-review-log-name-2 retains a report-only evidence filename error (compile.log versus output.log), corrected without changing audited inputs.',
 'historical_unused_pin_drift':historical_unused_pin_drift,
 'historical_pin_qualification':'Three early builds catalogued a visible but unimported older ScalarsMeaning.olean. Its later replacement by successful meaning-build-2 is not current-input equality for those historical extras. Their source import closures exclude Meaning; all other historical pins and all four new build pin sets are current. The fresh audit binds all eight current source/artifact identities. Initial review-helper rejection of the overbroad all-historical-pins-current claim is preserved in failed-review-historical-pins-1.',
 'collector_runner_review':'Exact four new module owners, complete TYPE/BODY/inductive graph including quotient type refs, all-owned builtin/memo axiom agreement. Probe and collector actual imports agree; all actual primary artifacts, available sources and all four sidecar presence/hash states bound. Current re-resolution and hashes independently checked.',
 'reviewed_files':{str(p):sha(p) for p in files},'writes':'Only this helper and review in scalar-reconstruction/reviews. No bound source/artifact, audit output or frozen package changed.'}
OUT.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'report':str(OUT),'sha256':sha(OUT),'verified':report['verified']},indent=2))
