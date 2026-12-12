from pathlib import Path
import ast,json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=R/'verification/work-native-joint-specification/reviews';F=Y/'mapping/final-state-review';A=R/'verification/native-kernel-return-canonical-checkpoint';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=F/'review_final_state.py';inputs=F/'reviewer-inputs.json';assert sha(p)=='cd1cd7a9ce0558002fd8cab5d9a5876e946bb13874f72c7bd395fd3fd0f5743d';assert sha(inputs)=='6f3ab34a50074e5674ade02ae63f70cae866acdd475db0161416417c06836ca3'
for rel,h in read(inputs)['files'].items():assert sha(R/rel)==h,rel
source=p.read_text();tree=ast.parse(source)
old=(F/'before-prefix-schema-correction/review_final_state.py').read_text()
removed=" assert actual['forbidden_absent']==sorted(set(g['forbidden'])-expected-expectedfixed)"
added=" expanded=(set(g['forbidden']) & rows.keys()) | {n for n in rows if any(n.startswith(p) for p in g['forbidden_prefixes'])}\n assert actual['forbidden_absent']==sorted(expanded-expected-expectedfixed)"
assert old.replace(removed,added)==source
# Static-only whole-review assessment; exercise only the two schema loops using
# frozen canonical data, not the final reviewer or its current-main prerequisites.
raw=read(A/'local-references-raw.json');base={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')};fresh={r['name']:r for r in read(A/'owned-axioms.json')['rows']+read(A/'shared-owned-axioms.json')['rows']}
rows={}
for r in raw:
 if r['name'] in fresh:ax=fresh[r['name']]['builtin_axioms']
 else:ax=base[r['name']]['axioms']
 rows[r['name']]={**r,'axioms':ax,'axioms_audited':True}
namespace={'rows':rows,'native':read(Y/'checker/final-preflight.json')['native_kernel_return_audit'],'allg':read(A/'local-all-owned-route-gates.json'),'specs':read(A/'route-specs.json'),'fixed':set(read(A/'fixed-supplier-inventory.json')),'cache':{}}
closure=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='closure')
exec(compile(ast.Module(body=[closure],type_ignores=[]),str(p),'exec'),namespace)
loops=[n for n in tree.body if isinstance(n,ast.For) and isinstance(n.target,ast.Tuple) and isinstance(n.target.elts[0],ast.Name) and n.target.elts[0].id=='root']
assert len(loops)==2
for node in loops:exec(compile(ast.Module(body=[node],type_ignores=[]),str(p),'exec'),namespace)
write_calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in {'write_text','write_bytes','unlink','rename','mkdir','touch'}]
assert len(write_calls)==1 and write_calls[0].func.attr=='write_text' and isinstance(write_calls[0].func.value,ast.Name) and write_calls[0].func.value.id=='out'
result={'status':'passed','unresolved':[],'reviewed_reviewer_sha256':sha(p),'reviewed_inputs_sha256':sha(inputs),'input_files_rehashed':len(read(inputs)['files']),
 'resolved_findings':[{'prior_source_sha256':sha(F/'before-prefix-schema-correction/review_final_state.py'),'finding':'Per-owner absent-name comparison omitted existing prefix expansion.','resolution':'Exactly two lines now compute explicit local exclusions plus all matching local prefix vertices; all original gates retained.','corrected_schema_loops_checked':{'all_owned':409,'selected':67}}],
 'reviewed_scope':['Only one private final-state-review.json write, guarded against overwriting; no main/original writes or workflow/checker function imports.','Final main hash is explicit CLI input; exact application, workflow, runner, frozen package and fresh24-module foundation lineage are checked before final output.','All155 sources,5926 owners,3673 public theorems,4014 owned theorems,538 public core theorems and1407/471 foundation census are independently checked.','Original1830-file raw snapshot remains distinct from1823 nonmetadata files and7 metadata entries;461 copied Drk files independently rehashed.','All43 previous top records and126 old stages reconstruct exactly;15 new stages and one new top obey approved input boundaries.695 source-ledger records change only report hashes/timestamps;35/136/3 coverage stays fixed.','All407 new plus2 shared old AX sets and owner gates match focused canonical evidence; all409 source variants preserve expressions with only declared private-prefix relocation and exact two old-owner overlaps.','All1032 selected report records are independently traversed;67 distinct new roots and409 per-owner gates remain separate. Exactly257 old forbidden_absent fields receive the pinned two-name additions; every other old selected/owner field is identical.','Actual fixed-provider reachability is checked for all67 selected routes, separately from monitored expected exceptions and original context diagnostics.','The exact nine-step fail-stop finalization runner and its output hashes are required before successful final review.'],
 'scope':'Independent static review of the complete final155 reviewer, with rehash of26 sealed inputs and execution only of its two isolated route-schema loops on frozen canonical/preflight data. The full final-state reviewer was not executed and current main/finalization success is not asserted.'}
(D/'final155-reviewer-independent-review.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2));print('review_sha256',sha(D/'final155-reviewer-independent-review.json'))
