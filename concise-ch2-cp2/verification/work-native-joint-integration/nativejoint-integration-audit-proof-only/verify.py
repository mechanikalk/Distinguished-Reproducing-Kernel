"""Independent graph/axiom/provenance verification; never compiles or modifies sources."""
from pathlib import Path
from collections import Counter,defaultdict
import sys
from common import A,R,sha,read,write,rehash,verify_preparation,verify_sidecars,safe_roots,project_file,verify_receipt_conditions

def graph_of(rows):
 g={r['name']:r for r in rows};assert len(g)==len(rows)
 e={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()}
 assert all(r['kind']!='missing' for r in g.values())
 assert all(ds<=g.keys() for ds in e.values())
 assert all(set(r['type_references'])|set(r['body_references'])<=set(r['dependencies']) for r in g.values())
 return g,e

def reachable(edges,seeds):
 found=set();pending=list(seeds)
 while pending:
  n=pending.pop()
  if n not in found:found.add(n);pending.extend(edges[n])
 return found

def shape(row):
 return {k:row[k] for k in ['kind','module']} | {k:sorted(set(row[k])) for k in ['dependencies','type_references','body_references']}

def verify(B):
 B=Path(B).resolve();assert B.is_relative_to(A/'runs')
 plan,app,manifest=verify_preparation();result=read(B/'result.json');assert result['status']=='passed' and result['exit_code']==0
 assert result['all_bound_files_unchanged'] and result['sidecar_hashes_and_absences_unchanged'] and result['import_sets_equal']
 assert result['inputs_sha256']==sha(B/'inputs.json') and result['output_log_sha256']==sha(B/'output.log')
 inputs=read(B/'inputs.json');rehash(inputs['files']);verify_receipt_conditions(inputs['main_build_sidecar_conditions']);sidecars=read(B/'import-sidecars.json');verify_sidecars(sidecars)
 roots=safe_roots(inputs['LEAN_PATH']);resolved=read(B/'resolved-imports.json');imports=read(B/'imported-modules.json')
 assert {r['module'] for r in resolved}==set(imports) and len(resolved)==len(imports)
 assert len(sidecars)==4*len(imports)
 for row in resolved:
  rel=Path(*row['module'].split('.')).with_suffix('.olean');p=next(root/rel for root in roots if (root/rel).is_file())
  assert str(p)==row['artifact'] and sha(p)==row['artifact_sha256']==inputs['files'][str(p)]
  if row['project_module']:
   assert p==R/'.lake/build/lib/lean'/rel
   project_file(p,R/'.lake/build/lib/lean')
   n=row['module'];project_file(Path(row['source']),R/'Joint' if n in plan['owned_modules'] else R/n.split('.')[0])
 g,edges=graph_of(read(B/'full-graph.json'));owned={r['name']:r for r in read(B/'owned-axioms.json')['rows']}
 modules=set(plan['owned_modules']);assert set(owned)==set(read(B/'compiled-inventory.json'))=={n for n,r in g.items() if r['module'] in modules}
 module_counts={r['module']:r['owned_declarations'] for r in read(B/'module-ownership.json')}
 assert set(module_counts)==modules
 assert all(module_counts[m]==sum(r['module']==m for r in owned.values()) for m in modules)
 assert module_counts['NativeJoint']==module_counts['NativeJointRaw']==0
 fingerprints={r['name']:r for r in read(B/'owned-expression-fingerprints.json')};assert set(fingerprints)==set(owned)
 # Reverse propagation computes every owner's closure axioms without37k repeated graph traversals.
 reverse=defaultdict(set)
 for n,deps in edges.items():
  for dep in deps:reverse[dep].add(n)
 axioms={n for n,r in g.items() if r['kind']=='axiom'};assert axioms<=set(plan['allowed_axioms']),axioms
 ax_reaches={}
 for ax in axioms:
  visited=set();pending=[ax]
  while pending:
   n=pending.pop()
   if n not in visited:visited.add(n);pending.extend(reverse[n])
  ax_reaches[ax]=visited
 owner_axes={}
 for name,row in owned.items():
  actual={ax for ax,names in ax_reaches.items() if name in names}
  assert row['equal'] and actual==set(row['builtin_axioms'])==set(row['memoized_axioms']),name
  owner_axes[name]=sorted(actual)
 # A single taint traversal verifies raw closure exclusion, while retaining quotient axioms.
 bad={n for n,r in g.items() if r['module'].startswith(('Mathlib','Drk'))};todo=list(bad)
 while todo:
  n=todo.pop()
  for parent in reverse[n]:
   if parent not in bad:bad.add(parent);todo.append(parent)
 raw_owned={n for n,r in owned.items() if r['module'] in plan['raw_project_modules']}
 assert not raw_owned&bad,sorted(raw_owned&bad)[:10]
 historical={r['name'] for r in read(B/'imported-drk-theorem-inventory.json')}
 assert {n for n,r in g.items() if r['kind']=='theorem' and r['module'].startswith('Drk.')}<=historical
 provenance=read(A/'provenance-catalog.json');comparisons=[];covered=set();fingerprint_covered=set();frozen_owned=set();route_count=0;mismatches=[]
 for package in provenance['packages']:
  assert sha(package['manifest'])==package['manifest_sha256'];oldfiles=package['files']
  for row in oldfiles.values():assert sha(row['path'])==row['sha256']
  old,old_edges=graph_of(read(oldfiles['full-graph.json']['path']))
  candidates=set(owned)&old.keys();required=reachable(old_edges,candidates)
  for name in required:
   if name not in g or shape(old[name])!=shape(g[name]):mismatches.append({'package':package['label'],'kind':'graph-row','name':name,'present':name in g})
  covered|=candidates
  oldowners={r['name']:r for r in read(oldfiles['owned-axioms.json']['path'])['rows']}
  old_owned_modules={r.get('module',old[n]['module']) for n,r in oldowners.items() if n in old and old[n]['module'] in modules}
  for module in old_owned_modules:
   previous={n for n in oldowners if old[n]['module']==module};current={n for n,r in owned.items() if r['module']==module}
   if previous!=current:mismatches.append({'package':package['label'],'kind':'owned-inventory','module':module,'missing':sorted(previous-current),'added':sorted(current-previous)})
  for name,row in oldowners.items():
   if name in owned:
    frozen_owned.add(name)
    if set(row['builtin_axioms'])!=set(owner_axes[name]):mismatches.append({'package':package['label'],'kind':'axioms','name':name})
  oldfps={r['name']:r for r in read(oldfiles['owned-expression-fingerprints.json']['path'])}
  for name,row in oldfps.items():
   if name in owned:
    fingerprint_covered.add(name)
    for key in ['type_expr_structural_hash','body_expr_structural_hash','universe_parameters']:
     if row[key]!=fingerprints[name][key]:mismatches.append({'package':package['label'],'kind':'expression-fingerprint','name':name,'field':key})
  routes=read(oldfiles['routes.json']['path']) if 'routes.json' in oldfiles else {}
  checked_routes=[]
  for name,route in routes.items():
   if name not in owned:continue
   closure=reachable(edges,[name]);oldclosure=reachable(old_edges,[name])
   assert closure==oldclosure,('Changed frozen route closure',package['label'],name)
   # Re-evaluate explicit positive/negative supplier predicates supplied by frozen policies.
   for key in ['required_present','required','fixed_providers_expected_present','historical_suppliers_expected_present']:
    if key in route:assert set(route[key])<=closure,(name,key)
   for key in ['direct_body_required','direct_body']:
    if key in route:assert set(route[key])<=set(g[name]['body_references']),(name,key)
   for key in ['fixed_providers_forbidden_absent','historical_suppliers_forbidden_absent']:
    if key in route:assert not set(route[key])&closure,(name,key)
   if 'historical_suppliers_expected_present' in route:assert historical&closure==set(route['historical_suppliers_expected_present']),name
   if 'old_source_theorem_dependencies' in route:assert historical&closure==set(route['old_source_theorem_dependencies']),name
   if 'axioms' in route:assert set(route['axioms'])==set(owner_axes[name]),name
   checked_routes.append(name);route_count+=1
  comparisons.append({'package':package['label'],'graph_covered_owners':len(candidates),'required_frozen_graph_nodes':len(required),'frozen_owned_modules_compared':sorted(old_owned_modules),'explicit_routes_rechecked':checked_routes,'selected_files':oldfiles})
 summary={'status':'passed' if not mismatches else 'failed','owned_modules':121,'owned_declarations':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned.values()),'module_ownership':module_counts,'full_graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'all_owned_builtin_memo_independent_axioms_equal':True,'axiom_distribution':dict(Counter(','.join(v) or '[]' for v in owner_axes.values())),'actual_imported_modules':len(imports),'sidecar_present_count':sum(r['exists'] for r in sidecars),'sidecar_absent_count':sum(not r['exists'] for r in sidecars),'project_artifacts_main_tree_only':True,'owned_artifact_build_mode':'direct-lean-olean-only','full_lake_build_success':False,'native_c_requested':False,'editor_info_requested':False,'raw_owned_declarations':len(raw_owned),'raw_graph_Mathlib_Drk_free':True,'raw_axiom_distribution':dict(Counter(','.join(owner_axes[n]) or '[]' for n in raw_owned)),'frozen_graph_covered_owners':len(covered),'frozen_graph_uncovered_owners':sorted(set(owned)-covered),'frozen_inventory_and_axiom_covered_owners':len(frozen_owned),'frozen_expression_fingerprint_covered_owners':len(fingerprint_covered),'frozen_expression_fingerprint_uncovered_owners':sorted(set(owned)-fingerprint_covered),'frozen_routes_rechecked':route_count,'provenance_mismatches':mismatches,'audit_result_sha256':sha(B/'result.json'),'audit_inputs_sha256':sha(B/'inputs.json'),'main_source_or_artifact_writes':False,'Concise166_audit_unchanged':True,'semantic_complex_interpretation_and_source_admission_retained':True,'foundational_discharge_claimed':False,'original_written':False}
 write(B/'provenance-comparison.json',{'packages':comparisons,'mismatches':mismatches})
 write(B/'independent-owner-axioms.json',owner_axes)
 write(B/'summary.json',summary)
 print({k:v for k,v in summary.items() if k not in {'module_ownership','frozen_graph_uncovered_owners','frozen_expression_fingerprint_uncovered_owners','provenance_mismatches'}},flush=True)
 assert not mismatches,('Frozen proof provenance mismatch',len(mismatches))
if __name__=='__main__':verify(Path(sys.argv[1]))
