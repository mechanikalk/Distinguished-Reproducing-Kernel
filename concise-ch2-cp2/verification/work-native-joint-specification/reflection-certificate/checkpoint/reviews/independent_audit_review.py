"""Independent exact-cohort, sidecar, source-context and supplier audit review."""
from pathlib import Path
from collections import Counter
import hashlib,json,re
H=Path(__file__).resolve().parent;D=H.parent;A=D/'audit';J=D.parent
OUT=H/'structural-independent-audit-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
source_review=H/'root-source-review.json'
assert sha(source_review)=='fc250697966c6404ad5e8b25ff71e36978b7d847a8ced64cb79ef989c46903ce'
sr=read(source_review);assert sr['status']=='source-review-passed' and not sr['unresolved']
for p,h in sr['reviewed_files'].items():assert sha(p)==h,p
summary=read(A/'summary.json');result=read(A/'result.json');inputs=read(A/'inputs.json')
assert summary['status']==result['status']=='passed' and result['exit_code']==0
assert summary['inputs_sha256']==result['inputs_sha256']==sha(A/'inputs.json')
assert summary['audit_result_sha256']==sha(A/'result.json')
for f in ['bound_sources_artifacts_unchanged','all_actual_import_artifacts_bound','all_import_sidecars_presence_and_hashes_unchanged']:assert result[f]
builds={'NativeJointReflectionCertificate':'raw-build-2','NativeJointReflectionMeaning':'meaning-build-1',
        'NativeJointReflectionCode':'code-build-1','NativeJointReflectionMembership':'membership-build-1'}
all_pins=dict(inputs['files']);build_counts={};build_evidence=[];source_headers=set()
for module,attempt in builds.items():
    B=D/attempt;r=read(B/'result.json');i=read(B/'inputs.json');s=D/(module+'.lean');o=s.with_suffix('.olean')
    assert r['exit_code']==0 and r['bound_inputs_unchanged'] and r['all_bound_sidecars_presence_hashes_unchanged']
    assert r['inputs_sha256']==sha(B/'inputs.json')
    assert sha(s)==sha(B/'source.lean')==r['source_sha256'] and sha(o)==r['artifact_sha256']
    for p,h in i['files'].items():
        assert p not in all_pins or all_pins[p]==h,p
        all_pins[p]=h
    build_counts[attempt]=len(i['files'])
    build_evidence += [s,o,*[p for p in B.iterdir() if p.is_file()]]
    source_headers|={'Concise.'+module+'.'+n for n in re.findall(r'^(?:def|abbrev|theorem)\s+(\w+)',s.read_text(),re.M)}
for p,h in all_pins.items():assert sha(p)==h,p
assert result['command']==inputs['command']==[inputs['command'][0],'-DwarningAsError=true','-s','65536',str(A/'Audit.lean')]
sidecars=read(A/'import-sidecars.json');sm={(v['artifact'],v['path']):v for v in sidecars}
primaries={p for p in inputs['files'] if p.endswith('.olean')}
expected={(p,str(Path(p).with_suffix(e))) for p in primaries for e in ['.olean.private','.olean.server','.ilean','.ir']}
assert len(sm)==len(sidecars)==len(expected) and sm.keys()==expected
for v in sidecars:
    p=Path(v['path']);assert p.is_file()==v['exists']
    if v['exists']:assert sha(p)==v['sha256']==inputs['files'][str(p)]
    else:assert str(p) not in inputs['files'] and 'sha256' not in v
actual=read(A/'imported-modules.json');resolved=read(A/'resolved-import-artifacts.json')
assert len(actual)==len(set(actual))==5599 and not resolved['missing']
rr={v['module']:v for v in resolved['rows']};assert set(rr)==set(actual)
roots=[Path(p) for p in inputs['LEAN_PATH'].split(':')]
assert not any('/physics/fpl/v2' in str(p) for p in roots)
for name in actual:
    rel=Path(name.replace('.','/')+'.olean');p=next(h/rel for h in roots if (h/rel).is_file())
    assert str(p)==rr[name]['artifact'] and sha(p)==rr[name]['sha256']==inputs['files'][str(p)]
paths={v['artifact'] for v in rr.values()};actual_sidecars=[v for v in sidecars if v['artifact'] in paths]
assert len(actual_sidecars)==4*len(actual)
assert sum(v['exists'] for v in actual_sidecars)==result['actual_import_sidecar_present_count']==21930
assert sum(not v['exists'] for v in actual_sidecars)==result['actual_import_sidecar_absent_count']==466
checkpoint=J/'membership-checkpoint';manifest=read(checkpoint/'manifest.json')
for p,h in manifest['files'].items():assert sha(checkpoint/p)==h,p
assert summary['upstream_membership_manifest_sha256']==sha(checkpoint/'manifest.json')
assert summary['historical_context_policy_sha256']==sha(J/'membership-audit/context-sets.json')
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw)==22062
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v['kind']!='missing' for v in raw) and all(es<=g.keys() for es in edges.values())
assert all(edges[n]==set(v['dependencies']) for n,v in g.items()) and sum(map(len,edges.values()))==375428
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert set(owned)==set(read(A/'compiled-inventory.json'))==source_headers=={n for n,v in g.items() if v['module'] in builds}
assert len(owned)==42 and sum(v['kind']=='theorem' for v in owned.values())==21
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
old_inventory=read(A/'imported-drk-theorem-inventory.json');old={v['name'] for v in old_inventory};assert len(old)==len(old_inventory)
contexts={k:set(v) for k,v in read(J/'membership-audit/context-sets.json').items()}
T='Concise.NativeJointReflectionCertificate.';E='Concise.NativeJointReflectionMeaning.'
C='Concise.NativeJointReflectionCode.';M='Concise.NativeJointReflectionMembership.'
N='Concise.NativeJointMembership.'
member_groups={'Member':['source_state_type'],'member_iff':['admission_reproduction'],
 'solution_member':['admission_reproduction'],'solution_native':['scalar_readout'],'solution_full_native':['scalar_readout'],
 'solution_member_at':['orbit_admission'],'solution_history':['full_history'],
 'solution_source_sections':['source_sections','admission_reproduction'],'solution_four_returns':['four_return'],
 'solution_exists_of_source':['admission_reproduction']}
forbidden_imported={'Concise.NativeJointOperatorCertificate.accepted','Concise.NativeJointOperatorCertificate.certificate',
 'Concise.NativeJointOperatorMeaning.exists_operator','Concise.NativeJointOperatorMeaning.exists_of_accepted',
 'Concise.NativeJointQuarterTurnCertificate.accepted','Concise.NativeJointQuarterTurnCertificate.add_accepted',
 'Concise.NativeJointQuarterTurnMeaning.square','Concise.NativeJointQuarterTurnMeaning.additive'}
assert not forbidden_imported&g.keys()
assert not any(n.startswith(('Concise.NativeJointSpecificationMeaning.','Concise.NativeJointSpecificationCertificate.',
                            'Concise.NativeJointOperatorReflection')) for n in g)
cache={}
def closure(root):
    if root not in cache:
        seen,todo=set(),[root]
        while todo:
            n=todo.pop()
            if n not in seen:seen.add(n);todo.extend(edges[n]-seen)
        cache[root]=seen
    return cache[root]
routes=read(A/'routes.json');assert set(routes)==set(owned)
owner_results={};category_counts=Counter()
for n,v in owned.items():
    c=closure(n);ax=axes&c;groups=['none']
    assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==ax
    if n.startswith(T) or n.startswith(C):
        assert not ax and not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
        if n.startswith(C):assert not {T+'accepted',E+'exists_reflection',E+'exists_of_accepted'}&c
    elif n.startswith(E):
        if n in {E+'exists_of_accepted',E+'exists_reflection'}:
            assert ax==axes and 'Concise.NativeJointScalarReflectionSemantics.ComplexInterpretation' in g[n]['type_references']
        else:assert not ax
        if n==E+'exists_of_accepted':assert not {T+'certificate',T+'accepted',E+'exists_reflection'}&c
        if n==E+'exists_reflection':assert {T+'certificate',T+'accepted',E+'exists_of_accepted'}<=c
        assert not any(q.startswith((C,M)) for q in c)
    else:
        assert n.startswith(M) and ax==axes;groups=member_groups[n[len(M):]]
        assert not {T+'accepted',E+'exists_reflection',E+'exists_of_accepted'}&c
        if n!=M+'Member':assert {C+'accepted',C+'code_accepted',C+'certificate',T+'certificate',
                                'Concise.NativeJointCertificateBuilders.mapRule'}<=c
    expected_old=set().union(*(contexts[group] for group in groups))
    assert c&old==expected_old
    route=routes[n]
    assert set(route['direct_body_required'])<=set(g[n]['body_references'])
    assert route['historical_context_groups']==groups and set(route['historical_suppliers_expected_present'])==expected_old
    assert route['dependency_count']==len(c) and set(route['axioms'])==ax
    owner_results[n]={'kind':v['kind'],'axioms':sorted(ax),'closure_size':len(c),
                     'context_groups':groups,'retained_historical_suppliers':len(expected_old)}
    category_counts[v['module']]+=1
assert category_counts=={'NativeJointReflectionCertificate':15,'NativeJointReflectionMeaning':6,
                        'NativeJointReflectionCode':11,'NativeJointReflectionMembership':10}
critical_direct={
 T+'certificate':{'Concise.NativeJointOperatorCertificate.squareCoordinate','Concise.NativeJointOperatorCertificate.addCoordinate',
                 T+'involutiveCoordinate',T+'addCoordinate',T+'anticommuteCoordinate'},
 T+'accepted':{'of_decide_eq_true','Concise.NativeJointCombinedCore.check',T+'certificate'},
 C+'certificate':{'Concise.NativeJointCertificateBuilders.mapRule','Sum.inl',T+'certificate'},
 C+'accepted':{'of_decide_eq_true','Concise.NativeJointBooleanChecker.check',C+'certificate'},
 C+'code_accepted':{'Concise.NativeJointBooleanProofCodecs.rawCheck_encode',C+'accepted'},
 E+'exists_of_accepted':{E+'sentence_meaning','Concise.NativeJointExtensible.check_sound','Concise.NativeJointAdjointCertificateMeaning.rules_sound'},
 E+'exists_reflection':{E+'exists_of_accepted',T+'certificate',T+'accepted'},
 M+'solution_native':{N+'accepted_sound',C+'code_accepted'},
 M+'solution_full_native':{E+'sentence_meaning',M+'solution_native'}}
for n,wanted in critical_direct.items():assert wanted<=set(g[n]['body_references'])
dist=dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values()))
assert dist==summary['axiom_distribution']=={'[]':30,'Classical.choice,Quot.sound,propext':12}
assert not summary['point_group_axioms_internalized'] and summary['source_admission_retained']
assert not summary['primitive_existence_proved'] and not summary['scalar_field_reconstructed']
failed=D/'raw-build-1';failure=read(failed/'result.json')
assert failure['exit_code']!=0 and failure['source_sha256']==sha(failed/'source.lean')
assert failure['inputs_sha256']==sha(failed/'inputs.json')
files=[source_review,Path(__file__),D/'source-cohort.json',*build_evidence,*[p for p in failed.iterdir() if p.is_file()],
 *[A/n for n in ['result.json','inputs.json','summary.json','run.py','prepare.py','Audit.lean','collector-provenance.json',
 'check_routes.py','routes.json','full-graph.json','owned-axioms.json','compiled-inventory.json','owned-expression-fingerprints.json',
 'imported-drk-theorem-inventory.json','imported-modules.json','resolved-import-artifacts.json','import-sidecars.json','output.log']],
 checkpoint/'manifest.json',J/'membership-audit/context-sets.json']
report={'status':'independent-audit-review-passed','reviewer':'/root/structural_review','unresolved':[],
 'source_review':{'path':str(source_review),'sha256':sha(source_review)},
 'verified':{'audit_input_files_rehashed':len(inputs['files']),'strict_build_pin_counts':build_counts,
             'unique_current_files_rehashed':len(all_pins),'upstream_checkpoint_files_rehashed':len(manifest['files']),
             'actual_primary_imports_re_resolved':5599,'all_visible_sidecar_locations_checked':len(sidecars),
             'actual_present_sidecars_rehashed':21930,'actual_absent_sidecars_rechecked':466,
             'owned_declarations':42,'owned_theorems':21,'graph_nodes':22062,'complete_union_edges':375428,
             'missing_nodes':0,'omitted_type_body_edges':0,'all_owned_routes_verified':42,
             'module_owner_counts':dict(category_counts),'axiom_distribution':dist},
 'owners':owner_results,
 'findings':['Raw joint J/K certificate, mapped complete certificate and exact numeral acceptance all have empty axiom closures. Raw data reuse is confined to coordinate proof builders; neither old operator certificate/acceptance nor external reflection-model suppliers occur.',
   'The arbitrary exact-meaning boundary is fixed-certificate independent. Standalone fixed meaning uses its own raw acceptance. Code and member routes instead use their actual mapped certificate checked again by decide, excluding raw accepted and fixed existence-meaning suppliers.',
   'All member owners retain exactly the prior source-state/admission/history/readout/return contexts. The native full five-clause meaning follows via the new exact sentence interpretation and native member soundness, under the unchanged execution datum.',
   'Thirty owners are AX[]; twelve meaning/member owners retain the standard three axioms. ComplexInterpretation, source admission and point/scalar foundations remain. No field, primitive existence, source-axiom elimination or materialized numeral benchmark is claimed.'],
 'collector_runner_review':'Exact four-module ownership and complete TYPE/BODY/inductive closure including quotient type refs; all built-in/memo axiom reports independently reproduced by graph reachability. Current primary import resolution and all four sidecar locations verified against before/after bound collector evidence. No Lean rebuild performed.',
 'preserved_failure':{'attempt':'raw-build-1','result_sha256':sha(failed/'result.json'),'exit_code':failure['exit_code']},
 'reviewed_files':{str(p):sha(p) for p in files},'writes':'Only this review helper/report in reflection-certificate/reviews. No compiled module, audit output or prior frozen checkpoint changed.'}
OUT.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'report':str(OUT),'sha256':sha(OUT),'verified':report['verified']},indent=2))
