"""Independent fixed Code3 membership cohort/graph/sidecar review, no Lean run."""
from pathlib import Path
from collections import Counter
import hashlib, json
HERE=Path(__file__).resolve().parent;M=HERE.parent;J=M.parent
A=M/'fixed-audit-code3-sidecars';P=M/'fixed-audit-code3';B=M/'fixed-build-3'
OUT=HERE/'fixed-code3-independent-audit-review.json'
assert not OUT.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
source_review=HERE/'fixed-code3-independent-source-review.json'
assert sha(source_review)=='2566c67ce15c4598759d12957af3dcee637eb283e86eed4b4acc5b6d4f0c84dc'
sr=read(source_review)
assert sr['status']=='passed' and not sr['unresolved']
for p,h in sr['reviewed_files'].items():assert sha(p)==h,p
r=read(A/'result.json');inp=read(A/'inputs.json');summary=read(A/'summary.json')
assert r['status']==summary['status']=='passed' and r['exit_code']==0
assert r['inputs_sha256']==sha(A/'inputs.json')
assert summary['audit_result_sha256']==sha(A/'result.json')
for f in ['bound_sources_artifacts_unchanged','all_actual_import_artifacts_bound','prior_and_actual_import_sets_equal',
          'all_import_sidecars_presence_and_hashes_unchanged','all_six_prior_collector_exports_byte_identical']:
    assert r[f]
for p,h in inp['files'].items():assert sha(p)==h,p
br=read(B/'result.json');bi=read(B/'inputs.json')
assert br['exit_code']==0 and br['bound_inputs_unchanged'] and br['inputs_sha256']==sha(B/'inputs.json')
for p,h in bi['files'].items():assert sha(p)==h,p
assert bi['code_build']==str(J/'joint-proof/specification-code-3')
assert br['code_build_result_sha256']==sha(J/'joint-proof/specification-code-3/result.json')
cohort=read(M/'fixed-source-cohort.json')
assert cohort['accepted_code_build']=='specification-code-3'
assert cohort['accepted_code_build_result_sha256']==br['code_build_result_sha256']
assert cohort['compositional_cohort_sha256']==sha(J/'compositional-accepted/cohort.json')
source=M/'NativeJointSpecificationSolutionMembership.lean'
assert sha(source)==br['source_sha256']==sha(B/'source.lean')
assert sha(source.with_suffix('.olean'))==br['artifact_sha256']
assert sha(B/'helper.py')==bi['files'][str(M/'build_fixed.py')]
checkpoint=J/'membership-checkpoint';manifest=read(checkpoint/'manifest.json')
for p,h in manifest['files'].items():assert sha(checkpoint/p)==h,p
assert summary['upstream_membership_manifest_sha256']==sha(checkpoint/'manifest.json')
assert (P/'Audit.lean').read_text().replace(str(P),str(A))==(A/'Audit.lean').read_text()
assert inp['LEAN_PATH']==read(P/'inputs.json')['LEAN_PATH']==(B/'LEAN_PATH').read_text().strip()
assert r['command']==inp['command']==[inp['command'][0],'-DwarningAsError=true','-s','65536',str(A/'Audit.lean')]

actual=read(A/'imported-modules.json');rr=read(A/'resolved-import-artifacts.json')
assert len(actual)==len(set(actual))==5665 and not rr['missing']
rows={row['module']:row for row in rr['rows']};assert set(rows)==set(actual)
roots=[Path(p) for p in inp['LEAN_PATH'].split(':')]
assert not any('/physics/fpl/v2' in str(p) for p in roots)
expected_sidecars={}
for name in actual:
    rel=Path(name.replace('.','/')+'.olean');art=next(p/rel for p in roots if (p/rel).is_file())
    assert str(art)==rows[name]['artifact']
    assert sha(art)==rows[name]['sha256']==inp['files'][str(art)]
    for ext in ['.olean.private','.olean.server','.ilean','.ir']:
        expected_sidecars[(name,str(art.with_suffix(ext)))]=ext
sidecars=read(A/'import-sidecars.json');side_map={(v['module'],v['path']):v for v in sidecars}
assert len(sidecars)==len(side_map)==len(expected_sidecars)==4*len(actual)
assert side_map.keys()==expected_sidecars.keys()
side_stats=Counter()
for key,v in side_map.items():
    p=Path(v['path']);assert p.is_file()==v['exists']
    if v['exists']:assert sha(p)==v['sha256']==inp['files'][str(p)]
    else:assert str(p) not in inp['files'] and 'sha256' not in v
    side_stats[(expected_sidecars[key],'present' if v['exists'] else 'absent')]+=1
present=sum(v['exists'] for v in sidecars);absent=len(sidecars)-present
assert present==r['import_sidecar_present_count'] and absent==r['import_sidecar_absent_count']
comparison=read(A/'unchanged-code3-exports.json');assert len(comparison)==6
for n,v in comparison.items():
    assert v['equal'] and sha(P/n)==sha(A/n)==v['prior_sha256']==v['fresh_sha256']

raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw)==59687
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v['kind']!='missing' for v in raw)
assert all(es<=g.keys() for es in edges.values())
assert all(edges[n]==set(v['dependencies']) for n,v in g.items())
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']}
assert len(owned)==9 and all(v['kind']=='theorem' for v in owned.values())
assert set(owned)==set(read(A/'compiled-inventory.json'))
assert set(owned)=={n for n,v in g.items() if v['module']=='NativeJointSpecificationSolutionMembership'}
old_inventory=read(A/'imported-drk-theorem-inventory.json');old={v['name'] for v in old_inventory}
assert len(old)==len(old_inventory)
contexts={k:set(v) for k,v in read(J/'membership-audit/context-sets.json').items()}
S='Concise.NativeJointSpecificationSolutionMembership.';T='Concise.NativeJointSpecificationMembership.'
N='Concise.NativeJointMembership.';C='Concise.NativeJointSpecificationCode.';Q='Concise.NativeJointSpecificationCertificate.'
CC='Concise.NativeJointCompositionalCertificate.'
spec={
 'solution_member':(['admission_reproduction'],[T+'member_iff',C+'code_accepted']),
 'solution_native':(['scalar_readout'],[T+'native_of_accepted',C+'code_accepted']),
 'solution_full_native':(['scalar_readout'],[T+'native_full_of_accepted',C+'code_accepted']),
 'solution_source':(['source_specification_type'],[T+'source_of_accepted',C+'code_accepted']),
 'solution_member_at':(['orbit_admission'],[T+'member_at',S+'solution_member']),
 'solution_history':(['full_history'],[N+'member_history',S+'solution_member']),
 'solution_source_sections':(['source_sections','admission_reproduction'],[N+'member_source_sections',S+'solution_member']),
 'solution_four_returns':(['four_return'],[T+'member_four_returns',S+'solution_member']),
 'solution_exists_of_source':(['admission_reproduction'],[T+'member_exists_of_source',C+'code_accepted'])}
assert set(owned)=={S+n for n in spec}
def closure(root):
    seen,todo=set(),[root]
    while todo:
        n=todo.pop()
        if n not in seen:seen.add(n);todo.extend(edges[n]-seen)
    return seen
routes=read(A/'routes.json');owner_results={};node_checks={CC+'cAccepted'+str(i) for i in range(569)}
for suffix,(groups,direct) in spec.items():
    n=S+suffix;c=closure(n);expected=set().union(*(contexts[group] for group in groups))
    assert old&c==expected
    assert set(direct)<=set(g[n]['body_references'])
    assert {C+'code_accepted',Q+'accepted','Concise.NativeJointSpecificationLiteral.certificate'}<=c
    assert node_checks<=c
    assert not any(v.startswith('Concise.NativeJointSpecificationMeaning.') for v in c)
    assert owned[n]['equal'] and set(owned[n]['builtin_axioms'])==set(owned[n]['memoized_axioms'])==axes&c==axes
    assert routes[n]['dependency_count']==len(c) and set(routes[n]['historical_suppliers_expected_present'])==expected
    assert set(routes[n]['axioms'])==axes and set(routes[n]['direct_body_required'])==set(direct)
    owner_results[n]={'closure_size':len(c),'axioms':sorted(axes),'retained_historical_supplier_count':len(expected),
                     'exact_context_groups':groups,'actual_compositional_node_checks':len(c&node_checks),
                     'fixed_semantic_provider_absent':True}
numeric=closure(C+'code_accepted')
assert not numeric&old and numeric&axes=={'propext','Quot.sound'}
assert {Q+'accepted','Concise.NativeJointSpecificationLiteral.certificate','Concise.NativeJointBooleanProofCodecs.rawCheck_encode'}<=numeric
assert summary['raw_numeric_acceptance_axioms']==sorted(numeric&axes)
assert summary['owned_count']==9 and summary['full_graph_nodes']==len(g)
assert summary['source_admission_retained'] and not summary['primitive_existence_proved']
assert not summary['primitive_unique_solution_proved'] and not summary['axiom_free_semantic_claimed']

files=[source_review,Path(__file__),source,source.with_suffix('.olean'),M/'fixed-source-cohort.json',M/'build_fixed.py',
       *[B/n for n in ['result.json','inputs.json','source.lean','helper.py','compile.log']],
       *[A/n for n in ['result.json','inputs.json','summary.json','run.py','Audit.lean','prepare.py','check_routes.py',
                      'collector-provenance.json','full-graph.json','owned-axioms.json','compiled-inventory.json',
                      'owned-expression-fingerprints.json','imported-drk-theorem-inventory.json','imported-modules.json',
                      'routes.json','resolved-import-artifacts.json','import-sidecars.json','unchanged-code3-exports.json','output.log']],
       J/'membership-audit/context-sets.json',checkpoint/'manifest.json',J/'compositional-accepted/cohort.json',
       J/'joint-proof/specification-code-3/result.json',J/'joint-proof/NativeJointSpecificationCode.lean',
       J/'joint-proof/NativeJointSpecificationCode.olean']
report={'status':'independent-audit-review-passed','reviewer':'/root/structural_review','unresolved':[],
 'scope':'Read-only independent current source/build gate, complete graph closures, exact historical supplier policy and sidecar-complete current audit cohort. No Lean compile or proof edits.',
 'source_review':{'path':str(source_review),'sha256':sha(source_review)},
 'verified':{'audit_input_files_rehashed':len(inp['files']),'strict_member_build_pins_rehashed':len(bi['files']),
             'upstream_arbitrary_membership_checkpoint_files_rehashed':len(manifest['files']),
             'actual_primary_imports_re_resolved':len(actual),'sidecar_locations':len(sidecars),
             'present_sidecars_rehashed':present,'absent_sidecars_checked':absent,
             'six_prior_exports_byte_identical':True,'graph_nodes':len(g),'unique_union_edges':sum(map(len,edges.values())),
             'owned_theorems':len(owned),'missing_nodes':0,'omitted_type_body_edges':0,
             'raw_boolean_numeric_acceptance_axioms':sorted(numeric&axes),'raw_numeric_old_Drk_suppliers':0},
 'owners':owner_results,
 'runner_review':'Same compiled member source/artifact and exact Code3 gate. Same collector apart from output directory; command changes no proof/checking behavior and retains documented -s 65536. Four sidecar paths per actual imported primary are recorded before the run, every present hash and every absence checked after; exact import set and six prior collector exports must match. Actual Code3 imported source/artifact hashes rechecked; old default-stack failure remains preserved.',
 'foundation_limit':'The nine results prove actual checked-certificate membership, interpretations and histories only under their explicit source assumptions and existing complex section model. Source admission/existence and historical source history laws remain. All nine semantic/member results retain Classical.choice, Quot.sound and propext. This neither creates the datum from primitive geometry nor shows all mathematical propositions are generated internally.',
 'reviewed_files':{str(p):sha(p) for p in files},'writes':'Only this review helper and report in membership/reviews; no compiled modules or audit outputs changed.'}
OUT.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'report':str(OUT),'sha256':sha(OUT),'verified':report['verified']},indent=2))
