from pathlib import Path
from collections import Counter
import hashlib,json
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];A=Z/'audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
cohort=read(Z/'prototype-source-cohort.json');assert sha(Z/'prototype-source-cohort.json')=='09be65e964593e38473bb613fc88205bb09dc66581d6227568882794d7576e1e'
roots=set(cohort['core_modules']);build=read(D/'restricted-build-result.json');inventory=read(D/'inventory-result.json')
assert build['status']=='passed' and build['exit_code']==0 and build['all_bound_sources_artifacts_unchanged'] and len(build['results'])==4
assert all(r['exit_code']==0 and r['artifact_matches_frozen_prototype'] for r in build['results'])
assert build['inputs_sha256']==sha(D/'restricted-inputs.json') and inventory['status']=='passed' and inventory['exit_code']==0 and inventory['inputs_sha256']==sha(D/'inventory-inputs.json')
for rel,h in read(D/'inventory-inputs.json')['forest_sha256'].items():assert sha(D/'forest'/rel)==h,rel
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['all_actual_imported_modules_bound']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(A/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
for rel,h in run['outputs'].items():assert sha(A/rel)==h,rel
ax=read(A/'owned-axioms.json');rows=[r for r in ax['rows'] if r['module'] in roots]
assert len(rows)==63 and sum(r['kind']=='theorem' for r in rows)==19
assert all(r['equal'] and r['builtin_axioms']==r['memoized_axioms']==[] for r in rows)
standalone={r['name']:{k:r[k] for k in ['module','kind']} for r in read(D/'restricted-owned-inventory.json')}
assert standalone=={r['name']:{k:r[k] for k in ['module','kind']} for r in rows}
imports=read(D/'restricted-imported-modules.json');assert not any(n.startswith(('Mathlib','Drk')) for n in imports)
G={r['name']:r for r in read(A/'full-graph.json')};closures=[];allreached=set()
for row in rows:
 seen=set();todo=[row['name']]
 while todo:
  n=todo.pop()
  if n in seen:continue
  assert n in G and G[n]['kind']!='missing';seen.add(n);todo+=G[n]['dependencies']
 assert not any(G[n]['kind']=='axiom' for n in seen)
 assert not any(G[n]['module'].startswith(('Mathlib','Drk')) for n in seen)
 assert not any(n=='sorryAx' for n in seen)
 allreached|=seen
 closures.append({'name':row['name'],'module':row['module'],'kind':row['kind'],'full_imported_dependency_count':len(seen),'builtin_memo_axioms':[],'no_mathlib_or_drk_declaration_dependencies':True})
review={
 'status':'passed-independent-four-core-source-and-restricted-build-review','unresolved':[],
 'source_cohort_sha256':sha(Z/'prototype-source-cohort.json'),'reviewed_sources':{r['source']:r['source_sha256'] for r in cohort['modules'] if r['module'] in roots},
 'restricted_build_sha256':sha(D/'restricted-build-result.json'),'restricted_inventory_result_sha256':sha(D/'inventory-result.json'),
 'fresh_external_audit_result_sha256':sha(A/'Audit-result.json'),'fresh_external_axiom_report_sha256':sha(A/'owned-axioms.json'),'fresh_external_graph_sha256':sha(A/'full-graph.json'),
 'core_modules':sorted(roots),'actual_core_declarations':63,'actual_core_theorems':19,'core_axiom_union':[],
 'isolated_sources_and_nine_dependency_modules':13,'isolated_artifacts_byte_identical_to_audited_prototypes':True,
 'reflection_inventory_imported_modules':len(imports),'reflection_helper_imports_Lean_standard_library':True,'mathlib_drk_imports_in_restricted_environment':[],
 'full_core_dependency_union_count':len(allreached),'dependency_module_counts':dict(sorted(Counter(G[n]['module'] for n in allreached).items())),
 'fresh_axiom_queries_by_this_reviewer':0,'reused_fresh_queries':63,'owned_closures':closures,
 'mathematical_review':[
 'Adjoint transfer is the formal star-polynomial equality <z,U w>=<U* z,w> for arbitrary four complex matrix entries and arbitrary vectors. The adjoint places conjugated column entries correctly; no unitarity or prior kernel-return theorem is used by the certificate.',
 'NativeEqualityCore.kernelProof transports the polynomial equality through the exact compact cubic and total inverse-cubic branches by congruence. It does not cancel denominators or assert analytic extension at a pole.',
 'The six-field finite-sum Problem stores ambient parameters, row binders, nonzero guards, equality premises and both bodies. Every binder is forbidden in ambient hypotheses and parameters. Repeated binder indices are harmless because instantiate writes the same row value at each occurrence; unrelated free variables remain universally quantified by HoldsProblem.',
 'The generic finite-sum checker checks one symbolic row using the generic equality proof language. Soundness transports guards/premises along row substitution and then inducts over every finite list of arbitrary row valuations, including the empty list. No fixed finite bound or theorem-name acceptance branch is encoded.',
 'The expansion Problem binds precisely label coordinates6,7 and coefficient8, leaving arbitrary matrix/evaluation coordinates0 through5 ambient. The checked body multiplies the adjoint kernel identity by an arbitrary coefficient; the generic sum binder subsequently covers arbitrary finite expansions.',
 'The codec serializes all six fields in exact nested order with tag12 and reuses the arbitrary equality-proof codec. Unconditional roundtrips and injectivity cover arbitrary lists and terms; checkCode decodes both whole objects before calling the generic finite-sum checker. It contains no supplied truth field or target-specific acceptance shortcut.'
 ],
 'limits':'AX[] applies to the exact63 owners of these four computational core modules. Their complex/section interpretation and full Specification assembly remain separately audited semantic work with retained foundations; this review neither proves foundation elimination nor approves the entire new semantic/member cohort. No main or original source was written.'}
(D/'independent-core-review.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({k:v for k,v in review.items() if k not in ['owned_closures','dependency_module_counts','mathematical_review']},indent=2));print('review_sha256',sha(D/'independent-core-review.json'))
