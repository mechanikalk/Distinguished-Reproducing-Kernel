from pathlib import Path
from collections import Counter,defaultdict
import hashlib,json
D=Path(__file__).resolve().parent;B=D.parent;J=B.parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert read(D/'result.json')['status']=='passed'
raw=read(D/'full-graph.json');rows={r['name']:r for r in raw};data=read(D/'owned-axioms.json');owned={r['name']:r for r in data['rows']};assert len(rows)==len(raw)==1414 and len(owned)==data['owned_count']==352;assert set(owned)==set(read(D/'compiled-inventory.json')) and all(r['kind']!='missing' for r in rows.values())
def edges(n):return set(rows[n]['dependencies'])|set(rows[n]['type_references'])|set(rows[n]['body_references'])
assert all(k in rows for n in rows for k in edges(n));cache={}
def closure(n):
 if n not in cache:
  todo=[n];seen=set()
  while todo:
   k=todo.pop()
   if k in seen:continue
   seen.add(k);todo+=list(edges(k))
  cache[n]=seen
 return cache[n]
axes={n for n,r in rows.items() if r['kind']=='axiom'};assert axes=={'propext','Quot.sound'}
N='Concise.NativeJointBooleanChecker.';E='Concise.NativeJointExtensible.';oldg=read(B/'audit/all-owned-route-gates.json');gates={};prefixes=next(iter(oldg.values()))['forbidden_prefixes']
for n,r in owned.items():
 c=closure(n);assert sorted(axes&c)==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and r['equal'];assert not any(rows[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 if n in oldg:
  g=oldg[n];assert r['module']==g['module'] and r['kind']==g['kind'] and sorted(r['builtin_axioms'])==g['axioms']
  assert not set(g['forbidden'])&c;assert not any(k.startswith(p) for k in c for p in g['forbidden_prefixes'])
  if g['empty_axioms_required']:assert not r['builtin_axioms'];assert E+'Derivation' not in c
  gates[n]={**g,'full_dependency_count':len(c),'prior_gate_policy_retained':True}
 else:
  assert r['module']=='NativeJointBooleanCheckerEquivalence';ban={E+'check_sound',E+'closed_sound',E+'RuleSound',N+'check_sound',N+'check_derivation',N+'checkTyped_derivation'}
  assert not ban&c and not any(k.startswith(p) for k in c for p in prefixes)
  gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms']),'full_dependency_count':len(c),'empty_axioms_required':False,'forbidden':sorted(ban),'forbidden_prefixes':prefixes,'forbidden_modules':['Mathlib','Drk'],'contextual_exceptions':[],'scope':'Unconditional computational equivalence; no model-soundness theorem or target certificate supplies the proof.'}
specs=read(B/'audit/route-specs.json');new={
 'bind_isSome':[], 'provided_const':[], 'and_assoc':[],
 'castProof_isSome':[E+'castProof'],
 'lookupHyp_formula':[E+'lookupHyp',N+'lookupFormula'],
 'checkTyped_eq_old':[E+'checkTyped',N+'checkTyped',N+'castProof_isSome',N+'lookupHyp_formula',N+'bind_isSome',N+'provided_const'],
 'check_eq_old':[N+'checkTyped_eq_old',E+'check',N+'check']}
for k,req in new.items():specs[N+k]={'required':req,'direct_body':[N+'checkTyped_eq_old'] if k=='check_eq_old' else []}
routes={}
for n,s in specs.items():
 c=closure(n);assert set(s['required'])<=c,(n,set(s['required'])-c);assert set(s['direct_body'])<=set(rows[n]['body_references']),(n,set(s['direct_body'])-set(rows[n]['body_references']))
 routes[n]={**s,'module':owned[n]['module'],'kind':owned[n]['kind'],'axioms':sorted(owned[n]['builtin_axioms']),'full_dependency_count':len(c),'required_present':s['required'],'direct_body_present':s['direct_body']}
# Independently bind every shared generated equation to its actually selected
# previously audited variant. Structural fingerprints are not raw-body proofs.
oldowned={r['name']:r for r in read(B/'audit/owned-axioms.json')['rows']};eqowned={r['name']:r for r in read(B/'equivalence-audit/owned-axioms.json')['rows']};expressions={r['name']:r for r in read(D/'owned-expression-fingerprints.json')};variant=read(D/'generated-variant-resolution.json');assert len(variant['rows'])==35 and variant['actual_unique_combined_owned']==352 and variant['shared_body_variant_changed_from_first_count']==13
for n,v in variant['rows'].items():
 assert v['actual_axioms']==owned[n] and v['actual_expression']==expressions[n] and v['actual_graph_row']==rows[n]
 assert v['actual_type_universe_kind_axioms_match_both'] and (v['actual_fingerprints_and_refs_match_first'] or v['actual_fingerprints_and_refs_match_equivalence'])
 assert v['actual_axioms']==oldowned[n]
 assert {k:x for k,x in v['actual_axioms'].items() if k!='module'}=={k:x for k,x in eqowned[n].items() if k!='module'}
by=defaultdict(list)
for r in owned.values():by[r['module']].append(r)
s={'status':'passed','modules':4,'owned_count':352,'theorem_count':sum(r['kind']=='theorem' for r in owned.values()),'full_graph_nodes':1414,'all_owned_routes':len(gates),'selected_routes':len(routes),'previous_three_owned_count':141,'separate_equivalence_owned_count':246,'overlapping_generated_names':35,'shared_generated_body_variants_selected_from_equivalence':13,'new_unique_equivalence_owners':211,'boolean_core_empty_axiom_owners':21,'kernel_old_new_examples':36,'handled_logical_constructors':22,'physical_private_import_modules':12,'actual_imports_including_lean_tooling':2060,'no_mathlib_drk_imports':True,'unconditional_all_contexts_raw_proof_acceptance_equivalence':True,'no_raw_expression_preservation_claim':True,'variant_resolution_sha256':sha(D/'generated-variant-resolution.json'),'module_counts':{m:{'owners':len(rs),'theorems':sum(r['kind']=='theorem' for r in rs),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rs))} for m,rs in sorted(by.items())},'source_review_sha256':sha(J/'elaboration/reviews/boolean-checker-source-review.json'),'equivalence_source_review_sha256':sha(J/'elaboration/reviews/boolean-equivalence-source-review.json'),'scope':'Additive Boolean checker, accepted-to-existing-Derivation soundness,36 kernel old/new probes, and unconditional exact acceptance equivalence for arbitrary inference procedure/context/proof/formula. All22 logical constructors retained. Computation core AX[]; semantic/equivalence proofs retain propext/Quot.sound, not Classical.choice. Actual combined import handles35 duplicate generated names explicitly;13 compiled proof bodies select the evidenced Equivalence variant without changing statements or AX. No main source change, scalar foundation derivation, target opcode, or full joint certificate claim.'}
for name,value in [('all-owned-route-gates.json',gates),('route-specs.json',specs),('routes.json',routes),('summary.json',s)]:p=D/name;assert not p.exists();p.write_text(json.dumps(value,indent=2)+'\n')
print(json.dumps(s,indent=2))
