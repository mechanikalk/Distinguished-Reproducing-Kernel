"""Read-only independent operator membership source-cohort and audit review."""
from pathlib import Path
from collections import Counter
import hashlib,json
H=Path(__file__).resolve().parent;D=H.parent;A=D/'audit';J=D.parent
OUT=H/'structural-independent-audit-review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
review=H/'root-source-review.json'
assert sha(review)=='36bbeb504627999a5384cb52aefd11fbe44422eb376dda4b2919579e79cd65fc'
prior=read(review);assert prior['status']=='source-review-passed' and not prior['unresolved']
for p,h in prior['reviewed_files'].items():assert sha(p)==h,p
result=read(A/'result.json');inputs=read(A/'inputs.json');summary=read(A/'summary.json')
assert result['status']==summary['status']=='passed' and result['exit_code']==0
assert result['inputs_sha256']==summary['inputs_sha256']==sha(A/'inputs.json')
assert summary['audit_result_sha256']==sha(A/'result.json')
for f in ['bound_sources_artifacts_unchanged','all_actual_import_artifacts_bound','all_import_sidecars_presence_and_hashes_unchanged']:assert result[f]
all_pins=dict(inputs['files']);build_counts={};source_artifacts=[]
for module,attempt in [('NativeJointOperatorCode','code-build-1'),('NativeJointOperatorMembership','membership-build-1')]:
    B=D/attempt;r=read(B/'result.json');i=read(B/'inputs.json')
    assert r['exit_code']==0 and r['bound_inputs_unchanged'] and r['all_bound_sidecars_presence_hashes_unchanged']
    assert r['inputs_sha256']==sha(B/'inputs.json')
    s=D/(module+'.lean');o=s.with_suffix('.olean')
    assert sha(s)==r['source_sha256']==sha(B/'source.lean') and sha(o)==r['artifact_sha256']
    for p,h in i['files'].items():
        assert p not in all_pins or all_pins[p]==h,p
        all_pins[p]=h
    build_counts[attempt]=len(i['files'])
    source_artifacts += [s,o,*[B/n for n in ['source.lean','helper.py','result.json','inputs.json','compile.log']]]
for p,h in all_pins.items():assert sha(p)==h,p
assert result['command']==inputs['command']==[inputs['command'][0],'-DwarningAsError=true','-s','65536',str(A/'Audit.lean')]
sidecars=read(A/'import-sidecars.json');sm={(v['artifact'],v['path']):v for v in sidecars}
primaries={p for p in inputs['files'] if p.endswith('.olean')}
expected={(p,str(Path(p).with_suffix(e))) for p in primaries for e in ['.olean.private','.olean.server','.ilean','.ir']}
assert len(sidecars)==len(sm)==len(expected) and sm.keys()==expected
for v in sidecars:
    p=Path(v['path']);assert p.is_file()==v['exists']
    if v['exists']:assert sha(p)==v['sha256']==inputs['files'][str(p)]
    else:assert str(p) not in inputs['files'] and 'sha256' not in v
actual=read(A/'imported-modules.json');resolved=read(A/'resolved-import-artifacts.json')
assert len(actual)==len(set(actual))==5598 and not resolved['missing']
rr={v['module']:v for v in resolved['rows']};assert set(rr)==set(actual)
roots=[Path(p) for p in inputs['LEAN_PATH'].split(':')]
assert not any('/physics/fpl/v2' in str(p) for p in roots)
for name in actual:
    rel=Path(name.replace('.','/')+'.olean');p=next(h/rel for h in roots if (h/rel).is_file())
    assert str(p)==rr[name]['artifact'] and sha(p)==rr[name]['sha256']==inputs['files'][str(p)]
paths={v['artifact'] for v in rr.values()};actual_sidecars=[v for v in sidecars if v['artifact'] in paths]
assert len(actual_sidecars)==4*len(actual)
assert sum(v['exists'] for v in actual_sidecars)==result['actual_import_sidecar_present_count']==21930
assert sum(not v['exists'] for v in actual_sidecars)==result['actual_import_sidecar_absent_count']==462
checkpoint=J/'membership-checkpoint';manifest=read(checkpoint/'manifest.json')
for p,h in manifest['files'].items():assert sha(checkpoint/p)==h,p
assert summary['upstream_membership_manifest_sha256']==sha(checkpoint/'manifest.json')
assert summary['historical_context_policy_sha256']==sha(J/'membership-audit/context-sets.json')

rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows)==22009
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v['kind']!='missing' for v in rows) and all(es<=g.keys() for es in edges.values())
assert all(edges[n]==set(v['dependencies']) for n,v in g.items())
assert sum(map(len,edges.values()))==374397
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert len(owned)==21 and sum(v['kind']=='theorem' for v in owned.values())==13
assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in {'NativeJointOperatorCode','NativeJointOperatorMembership'}}
old_inventory=read(A/'imported-drk-theorem-inventory.json');old={v['name'] for v in old_inventory}
assert len(old)==len(old_inventory)
contexts={k:set(v) for k,v in read(J/'membership-audit/context-sets.json').items()}
C='Concise.NativeJointOperatorCode.';M='Concise.NativeJointOperatorMembership.';N='Concise.NativeJointMembership.'
T='Concise.NativeJointOperatorCertificate.';E='Concise.NativeJointOperatorMeaning.'
code_spec={
 'RuleCode':['Concise.NativeJointCombinedCore.RuleCode','Concise.NativeJointFiniteInference.RuleCode'],
 'inferRule':['Concise.NativeJointRuleUnion.infer','Concise.NativeJointCombinedCore.inferRule','Concise.NativeJointFiniteInference.inferRule'],
 'certificate':['Concise.NativeJointCertificateBuilders.mapRule','Sum.inl',T+'certificate'],
 'codec':['Concise.NativeJointRuleCodecs.finiteCombinedCodec'],
 'formulaCode':['Concise.NativeJointCodecs.encodeFormula',T+'sentence'],
 'proofCode':['Concise.NativeJointExtendedCodecs.encodeProof',C+'certificate'],
 'checkCode':['Concise.NativeJointBooleanProofCodecs.rawCheck',C+'inferRule'],
 'accepted':['of_decide_eq_true','Concise.NativeJointBooleanChecker.check',C+'certificate'],
 'formula_decodes':['Concise.NativeJointCodecs.decodeFormula_encode',T+'sentence'],
 'proof_decodes':['Concise.NativeJointExtendedCodecs.decodeProof_encode',C+'certificate'],
 'code_accepted':['Concise.NativeJointBooleanProofCodecs.rawCheck_encode',C+'accepted']}
member_spec={
 'Member':(['source_state_type'],[N+'Member',C+'proofCode',T+'sentence']),
 'member_iff':(['admission_reproduction'],[N+'member_iff',C+'code_accepted']),
 'solution_member':(['admission_reproduction'],[M+'member_iff']),
 'solution_native':(['scalar_readout'],[N+'accepted_sound',C+'code_accepted']),
 'solution_full_native':(['scalar_readout'],[E+'sentence_meaning',M+'solution_native']),
 'solution_member_at':(['orbit_admission'],[N+'member_at',M+'solution_member']),
 'solution_history':(['full_history'],[N+'member_history',M+'solution_member']),
 'solution_source_sections':(['source_sections','admission_reproduction'],[N+'member_source_sections',M+'solution_member']),
 'solution_four_returns':(['four_return'],[N+'member_four_returns',M+'solution_member']),
 'solution_exists_of_source':(['admission_reproduction'],[N+'member_exists_of_source',C+'code_accepted'])}
assert set(owned)=={C+n for n in code_spec}|{M+n for n in member_spec}
forbidden={T+'accepted',E+'exists_operator',E+'exists_of_accepted',
 'Concise.NativeJointQuarterTurnCertificate.accepted','Concise.NativeJointQuarterTurnCertificate.add_accepted',
 'Concise.NativeJointQuarterTurnMeaning.square','Concise.NativeJointQuarterTurnMeaning.additive'}
assert not forbidden&g.keys()
assert not any(n.startswith(('Concise.NativeJointSpecificationMeaning.','Concise.NativeJointSpecificationCertificate.')) for n in g)
def closure(root):
    seen,todo=set(),[root]
    while todo:
        q=todo.pop()
        if q not in seen:seen.add(q);todo.extend(edges[q]-seen)
    return seen
routes=read(A/'routes.json');assert set(routes)==set(owned)
owner_results={}
for n,v in owned.items():
    c=closure(n);ax=axes&c
    assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==ax
    if n.startswith(C):
        groups=['none'];direct=code_spec[n[len(C):]]
        assert not ax and not old&c and not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
    else:
        groups,direct=member_spec[n[len(M):]];assert ax==axes
        if n!=M+'Member':assert {C+'accepted',C+'code_accepted',C+'certificate',T+'certificate','Concise.NativeJointCertificateBuilders.mapRule'}<=c
    expected=set().union(*(contexts[group] for group in groups))
    assert old&c==expected and set(direct)<=set(g[n]['body_references'])
    route=routes[n]
    assert set(route['direct_body_required'])==set(direct) and route['dependency_count']==len(c)
    assert set(route['historical_suppliers_expected_present'])==expected and set(route['axioms'])==ax
    owner_results[n]={'kind':v['kind'],'closure_size':len(c),'axioms':sorted(ax),
                     'historical_context_groups':groups,'retained_historical_supplier_count':len(expected)}
assert dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values()))==summary['axiom_distribution']=={'[]':11,'Classical.choice,Quot.sound,propext':10}
assert summary['owned_count']==21 and summary['selected_routes']==21
assert summary['actual_mapped_certificate_acceptance_axioms']==summary['numeric_code_acceptance_axioms']==[]
assert summary['source_admission_retained'] and not summary['primitive_existence_proved'] and not summary['scalar_field_reconstructed']
files=[review,Path(__file__),H/'failed-review-schema-1/helper.py',H/'failed-review-schema-1/result.json',*source_artifacts,*[A/n for n in ['result.json','inputs.json','summary.json','Audit.lean',
 'run.py','prepare.py','collector-provenance.json','check_routes.py','routes.json','full-graph.json','owned-axioms.json',
 'compiled-inventory.json','owned-expression-fingerprints.json','imported-drk-theorem-inventory.json','imported-modules.json',
 'resolved-import-artifacts.json','import-sidecars.json','output.log']],checkpoint/'manifest.json',J/'membership-audit/context-sets.json']
report={'status':'independent-audit-review-passed','reviewer':'/root/structural_review','unresolved':[],
 'source_review':{'path':str(review),'sha256':sha(review)},
 'verified':{'audit_input_files_rehashed':len(inputs['files']),'strict_build_pins_rehashed':build_counts,
             'unique_current_files_rehashed':len(all_pins),'upstream_checkpoint_files_rehashed':len(manifest['files']),
             'actual_primary_imports_re_resolved':5598,'all_visible_sidecar_locations_checked':len(sidecars),
             'actual_present_sidecars_rehashed':21930,'actual_absent_sidecars_rechecked':462,
             'graph_nodes':22009,'complete_union_edges':374397,'owned_declarations':21,'owned_theorems':13,
             'raw_code_owners_all_AX_empty':11,'semantic_member_owners_all_standard_three':10,'selected_routes':21,
             'missing_nodes':0,'omitted_type_body_edges':0},
 'owners':owner_results,
 'findings':['The exact raw operator tree is mapped only through generic mapRule Sum.inl and is checked again by ordinary decide. Its acceptance and exact numeral-code acceptance are AX[], with no Mathlib or Drk dependency.',
   'Every semantic theorem reaches this actual mapped certificate and checked code. Full operator meaning proceeds via exact sentence_meaning and the native member soundness result, without fixed OperatorMeaning.exists_operator/exists_of_accepted, raw OperatorCertificate.accepted, quarter-turn target acceptances or whole-specification suppliers.',
   'All ten semantic owners retain exactly their documented original source-context sets. source_sections correctly uses the union with admission/reproduction. The Member abbreviation itself has only the original state-type context.',
   'The same execution datum is used. Source admission, admitted-source existence, source history laws, scalar interpretation and the standard three semantic axioms remain; no primitive existence, field reconstruction or axiom-free semantic closure is claimed.'],
 'collector_runner_review':'Exact two-module ownership and complete TYPE/BODY/inductive graph including quotient type refs. All owned built-in axiom reports independently agree with graph closures. Primary and all four visible sidecar locations are bound before execution and checked after; independent resolution confirms coverage of every actual import. No new build was run by reviewer.',
 'preserved_review_helper_failure':'failed-review-schema-1 preserves initial helper rejection of source-review-passed status; corrected only the exact expected report status. No audited input changed.',
 'reviewed_files':{str(p):sha(p) for p in files},'writes':'Only this helper and report under operator-membership/reviews. No proof, artifact, audit output or frozen package changed.'}
OUT.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'report':str(OUT),'sha256':sha(OUT),'verified':report['verified']},indent=2))
