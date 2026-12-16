"""Validate the achieved algebraic replacement without erasing the stronger failed guard."""
from collections import deque
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
build=read(D/'compile-4-result.json')
run=read(D/'Audit-result.json')
audit=read(D/'focused-audit.json')
graph={r['name']:r for r in read(D/'full-imported-graph.json')}
paths=read(D/'retained-filter-paths.json')
old='Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes'
new='Concise.AlgebraicPhase.form_eq_of_anchor_ball_cubes'
sample='Concise.AlgebraicPhase.quadratic_of_six_cube_samples'
standard={'propext','Classical.choice','Quot.sound'}
assert build['exit_code']==0 and build['source_sha256']==sha(D/'AlgebraicPhase.lean')
assert build['fixed119_sources_and_artifacts_unchanged'] and build['bound_fixed119_files']==238
assert '-DwarningAsError=true' in build['command'] and '-DwarningAsError=true' in run['command']
assert run['exit_code']==1 and run['bound_sources_and_artifacts_unchanged']
assert run['inputs_sha256']==sha(D/'audit-inputs.json')
assert 'Continuity-name exclusion failed: [Filter.Eventually.filter_mono]' in (D/'Audit.log').read_text()
for path,digest in read(D/'audit-inputs.json').items():assert sha(Path(path))==digest,path
assert audit['status']=='failed-named-exclusion'
for key in ['same_raw_type','same_universes_and_kind','different_proof_body','old_new_axiom_sets_equal']:
    assert audit[key] is True,key
owned={new,sample,new+'._simp_1_1'}
assert set(audit['owned_names'])==owned and audit['owned_count']==3
rows={r['name']:r for r in audit['axiom_rows']}
assert rows.keys()==owned|{old}
for name,row in rows.items():
    assert row['equal'] and row['builtin_axioms']==row['memoized_axioms'] and row['kind']=='theorem'
    assert set(row['builtin_axioms'])==(set() if name.endswith('._simp_1_1') else standard)
def closure(root):
    seen=set();pending=[root]
    while pending:
        name=pending.pop()
        if name in seen:continue
        seen.add(name);pending.extend(graph[name]['dependencies'])
    return seen
reached=closure(new);previous=closure(old)
assert len(reached)==audit['new_full_closure_count']==14530
assert len(previous)==audit['old_full_closure_count']==15391
absent={old,'ContinuousAt.eventually_ne','Metric.eventually_nhds_iff','Continuous.continuousAt'}
assert not absent&reached and absent==set(audit['forbidden_absent'])
assert {'ContinuousAt.eventually_ne','Metric.eventually_nhds_iff','Continuous.continuousAt'}<=previous
assert set(audit['required_present'])<=reached
retained='Filter.Eventually.filter_mono'
assert retained in reached and audit['forbidden_present']==[retained]
assert paths['focused_audit_sha256']==sha(D/'focused-audit.json')
assert paths['full_graph_sha256']==sha(D/'full-imported-graph.json')
for kind,edges in paths['paths'].items():
    assert edges and edges[0]['source']==new and edges[-1]['target']==retained
    if kind!='full':assert edges[0]['target'] in graph[new][kind+'_references']
    last=new
    for edge in edges:
        assert edge['source']==last and edge['target'] in graph[last]['dependencies']
        last=edge['target']
assert sample in graph[new]['body_references']
assert not absent&set(graph[new]['body_references'])
assert not re.search(r'\b(sorry|admit|axiom|opaque|unsafe)\b',(D/'AlgebraicPhase.lean').read_text())
result={'status':'passed-scoped-algebraic-proof-validation','fixed119_integration':False,
    'source_sha256':sha(D/'AlgebraicPhase.lean'),'artifact_sha256':sha(D/'AlgebraicPhase.olean'),
    'strict_compile_passed':True,'same_raw_type_universes_kind':True,
    'old_and_new_axioms':sorted(standard),'all3_experimental_owners_builtin_memo_checked':True,
    'generated_helper_axioms':[], 'explicit_old_branch_suppliers_absent':sorted(absent),
    'required_finite_sample_route':audit['required_present'],
    'old_full_closure_count':len(previous),'new_full_closure_count':len(reached),
    'stronger_exclusion':{'status':'failed-and-preserved','run_exit_code':1,'retained':retained,
        'evidence':'retained-filter-paths.json','type_entry':'instCommCStarAlgebraComplex',
        'body_entry':'Real.instStarOrderedRing'},
    'evidence_sha256':{name:sha(D/name) for name in [
        'compile-4-result.json','Audit-result.json','focused-audit.json','full-imported-graph.json',
        'retained-filter-paths.json','audit-inputs.json']},
    'scope':'A separate theorem proves the exact original statement by six bounded samples, coefficient interpolation, and nonzero cancellation. The three explicit old continuity/neighborhood branch lemmas are absent from its full imported closure. Generic filter/topological facts still occur through retained real/complex scalar structures, including the theorem type itself. The broader guard failed correctly and is not reclassified as a pass. This is not topology-free or axiom-free mathematics and is not integrated into fixed119.'}
(D/'scope-validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['evidence_sha256','scope','required_finite_sample_route']},indent=2))
