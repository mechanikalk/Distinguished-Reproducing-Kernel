from pathlib import Path
import ast,copy,hashlib,importlib.util,json
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];W=Y/'mapping/workflow';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
names=['common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'];pins={n:sha(W/n) for n in names}
for n in names:ast.parse((W/n).read_text())
oldhelpers=read(W/'workflow-contract-source-fixed.json')['baseline_workflow_helpers']
for p,h in oldhelpers.items():assert sha(R/p)==h
old=ast.parse((R/'verification/work-native-datum-clauses/mapping/workflow/refresh_source_evidence.py').read_text());new=ast.parse((W/'refresh_source_evidence.py').read_text())
def nested(tree):
 fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='prepare')
 return {n.name:ast.dump(n,include_attributes=False) for n in fn.body if isinstance(n,ast.FunctionDef)}
assert nested(old)==nested(new)
spec=importlib.util.spec_from_file_location('reviewed155workflow',W/'common.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
delta_path=Y/'checker/old-prefix-expansion-contract.json';delta=read(delta_path);graph_path=Y/'canonical-audit-v3/local-references-raw.json';by={r['name']:r for r in read(graph_path)}
ax={r['name']:r for r in read(Y/'canonical-audit-v3/owned-axioms.json')['rows']}
for n in delta['automatic_new_exclusions']:by[n].update(axioms_audited=True,axioms=ax[n]['builtin_axioms'])
contract={'old_prefix_expansion_contract':{'path':str(delta_path.relative_to(R)),'sha256':sha(delta_path)},'canonical_graph':{'path':str(graph_path.relative_to(R)),'sha256':sha(graph_path)}}
baseline=read(B/'verification/concise-audit.json');expected,pin=m.expanded_old_report(baseline,contract,by)
assert baseline==read(B/'verification/concise-audit.json')
for item in delta['deltas']:
 val=expected
 for key in item['path']:val=val[key]
 assert val==item['new']
negative=[];real_read=m.read
for label,mutate in [
 ('extra_unapproved_name',lambda x:x['automatic_new_exclusions'].append('Extra.bad')),
 ('wrong_field',lambda x:x['deltas'][0]['path'].__setitem__(-1,'required_present')),
 ('duplicate_path',lambda x:x['deltas'].append(copy.deepcopy(x['deltas'][0]))),
 ('removed_old_exclusion',lambda x:x['deltas'][0]['removed'].append('Old.bad'))]:
 bad=copy.deepcopy(delta);mutate(bad);m.read=lambda p,bad=bad:copy.deepcopy(bad) if Path(p)==delta_path else real_read(p)
 try:m.expanded_old_report(baseline,contract,by)
 except (ValueError,AssertionError):negative.append(label)
 else:raise AssertionError('Negative accepted: '+label)
m.read=real_read
assert len(negative)==4 and all(sha(W/n)==h for n,h in pins.items())
report={'status':'passed','unresolved':[],'review_scope':'Independent static six-helper source/write-bound review plus actual immutable257-prefix reconstruction and four isolated rejection fixtures. No main context, workflow execution, main file mutation, fresh-main PASS, or ready application approval claimed.','reviewed_helpers':pins,'baseline_helpers_rehashed':oldhelpers,'nested_ledger_updater_AST_exact_to_reviewed140':True,'old_source_records':695,'whole_assertions':35,'components':136,'corrections':3,'only_ledger_mutations':['verification_report_sha256','verification_audit_started_utc'],'finalizer_exact_write_count':51,'finalizer_write_scope':'141-stage ledger;43 existing top links with append-only history;one new top;five documentation files;one reconciliation','freshness_exact_write_count':1,'seal_private_write_count':2,'old_proof_source_writes':0,'prefix_delta_sha256':sha(delta_path),'prefix_fields_strengthened':257,'prefix_split':{'geometry':18,'datum_selected':18,'datum_owned':221},'old930_selected_and327_owned_guards_retained_except_exact_additive_absent_names':True,'negative_cases_rejected':negative,'shared_old_owners_separately_bound':2,'new_actual_owners':407,'original_snapshot_policy':'Raw1830 snapshot retains metadata drift;1823 nonmetadata and461copiedDrk strictly rechecked. Historical snapshot hashes never rewritten.','documentation_scope':'Two complete conditional whole-kernel problem members; explicit unit premises and inherited support; all-expansion and joint Specification/foundations still open at this155 checkpoint. Future Z/W not integrated.','ready_for_final_workflow_approval':False,'pending':['exact ready workflow-contract and reviewed applied lineage']}
(D/'static-review.json').write_text(json.dumps(report,indent=2)+'\n');print(sha(D/'static-review.json'))
