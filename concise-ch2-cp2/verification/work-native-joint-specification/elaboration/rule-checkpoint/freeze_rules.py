from pathlib import Path
import hashlib
import json
import shutil

E=Path(__file__).resolve().parent
J=E.parent
R=J.parents[1]
Q=E/'rule-checkpoint'
A=E/'rule-audit'
M=R/'verification/work-native-expansion-integration/mapping/next-joint-logic-review'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
assert not Q.exists()
peer=M/'rule-audit-independent-review.json'
assert sha(peer)=='61333c21bc5f5fea0116d7f33eae82cde8eacb2f6775505dfbff393e44e5ed5b'
pr=read(peer)
assert pr['status']=='passed-independent-auditor-policy-review' and pr['unresolved']==[]
assert pr['owned_count']==185 and pr['selected_route_count']==21
for rel,h in {**pr['reviewed_sha256'],**pr['source_review_sha256']}.items():
    assert sha(R/rel)==h,rel
assert sha(M/'review_rule_audit.py')==pr['review_helper_sha256']
result=read(A/'result.json'); inputs=read(A/'inputs.json')
assert result['status']=='passed' and result['exit_code']==0
assert result['bound_sources_artifacts_unchanged'] and result['all_imported_primary_artifacts_bound']
assert result['inputs_sha256']==sha(A/'inputs.json')
assert '-DwarningAsError=true' in result['command']
configs=[
 ('normalization','NativeJointReduction','reduction-build-1'),
 ('normalization','NativeJointNormalization','normalization-build-1'),
 ('normalization','NativeJointNormalizationInference','inference-build-1'),
 ('normalization','NativeJointRuleUnion','union-build-1'),
 ('normalization','NativeJointNormalizationChecks','checks-build-2'),
 ('rules','NativeJointCombinedCore','combined-build-1'),
 ('rules','NativeJointComplexRules','model-build-1'),
]
cohort=[]
for directory,module,build in configs:
    s=J/directory/(module+'.lean');o=s.with_suffix('.olean');b=J/directory/build
    v=read(b/'result.json');assert v['exit_code']==0 and v['bound_inputs_unchanged']
    assert '-DwarningAsError=true' in v['command']
    assert sha(s)==v['source_sha256'] and sha(o)==v['artifact_sha256']
    assert sha(b/'inputs.json')==v['inputs_sha256']==inputs['strict_source_builds'][module]['inputs_sha256']
    assert sha(b/'result.json')==inputs['strict_source_builds'][module]['result_sha256']
    cohort.append({'module':module,'source':str(s),'source_sha256':sha(s),'artifact':str(o),'artifact_sha256':sha(o),'build_result':str(b/'result.json'),'build_result_sha256':sha(b/'result.json'),'build_inputs_sha256':sha(b/'inputs.json')})
Q.mkdir();origins={}
def copy(p,dest):
    out=Q/dest;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,out)
    assert sha(p)==sha(out);origins[str(out.relative_to(Q))]=str(p)
def tree(p,dest):
    for f in sorted(p.rglob('*')):
        if f.is_file():copy(f,Path(dest)/f.relative_to(p))
for row,(directory,module,build) in zip(cohort,configs):
    for k in ['source','artifact']:copy(Path(row[k]),Path('sources')/directory/Path(row[k]).name)
for directory in ['normalization','rules']:
    for p in sorted((J/directory).iterdir()):
        if p.is_dir() and '-build-' in p.name:tree(p,Path('builds')/directory/p.name)
        if p.is_file() and p.suffix=='.py':copy(p,Path('build-helpers')/directory/p.name)
tree(A,'audit')
copy(peer,'reviews/rule-audit-independent-review.json')
copy(M/'review_rule_audit.py','reviews/review_rule_audit.py')
for name in ['normalization-source-review.json','combined-rule-source-review.json','review_normalization.py','review_combined_rules.py']:
    copy(E/'reviews'/name,Path('reviews')/name)
copy(Path(__file__),'freeze_rules.py')
(Q/'source-cohort.json').write_text(json.dumps({'status':'fixed-strictly-compiled-and-audited','modules':cohort},indent=2)+'\n')
upstreams={}
for p in [E/'sentence-checkpoint/manifest.json',J/'generic-checkpoint/manifest.json',J/'checkpoint/manifest.json']:
    assert p.exists();upstreams[str(p)]=sha(p);copy(p,Path('upstream-manifests')/(p.parent.name+'-manifest.json'))
summary={
 'status':'passed','modules':7,'owned_count':185,'owned_theorems':111,'full_graph_nodes':18411,
 'fresh_builtin_memo_queries':185,'axiom_distribution':pr['axiom_distribution'],
 'all_owned_routes':185,'selected_routes':21,'ordinary_selected_routes':20,'diagnostic_selected_routes':1,
 'exact_context_paths':pr['exact_context_paths'],'non_ComplexRules_173_no_Mathlib_Drk_closure':True,
 'CombinedCore3_empty_axioms':True,'all27_fixed_absent':True,'historical_suppliers_monitored':323,
 'strict_audit_result_sha256':sha(A/'result.json'),'strict_audit_inputs_sha256':sha(A/'inputs.json'),
 'independent_review_sha256':sha(peer),'upstream_manifests':upstreams,
 'joint_checked_certificate_constructed':False,'joint_member_constructed':False,'foundations_eliminated':False,
 'scope':'Generic normalization and typed computation rules plus an actual complex interpretation of the combined rule system. Arbitrary accepted joint proofs imply the complete source Specification; no such whole-joint certificate is constructed in these seven modules. Normalization is sound for arbitrary scalar operations; scalar reflection uses the explicit existing complex model. The only historical context is a numeric helper in the type of the final conditional source theorem.'}
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest={'status':'passed','files':files,'source_origins':origins,'modules':7,'fresh_owned_count':185,'scope':summary['scope'],'main_written':False,'original_written':False,'blanket_empty_axiom_claim':False}
(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'manifest':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(files)}))
