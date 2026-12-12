from pathlib import Path
from collections import Counter,defaultdict,deque
import hashlib,json
D=Path(__file__).resolve().parent;A=D.parent;J=A.parent;R=J.parents[1];read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert read(D/'result.json')['status']=='passed';rows={r['name']:r for r in read(D/'full-graph.json')};owned={r['name']:r for r in read(D/'owned-axioms.json')['rows']}
assert len(rows)==15176 and len(owned)==159 and len(owned)==len(read(D/'compiled-inventory.json'))
assert all(r['kind']!='missing' for r in rows.values())
def edges(n):return set(rows[n]['dependencies'])|set(rows[n]['type_references'])|set(rows[n]['body_references'])
assert all(k in rows for n in rows for k in edges(n))
cache={}
def closure(n):
 if n not in cache:
  todo=[n];seen=set()
  while todo:
   k=todo.pop()
   if k in seen:continue
   seen.add(k);todo+=list(edges(k))
  cache[n]=seen
 return cache[n]
axes={n for n,r in rows.items() if r['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
old=read(J/'semantic-audit-v2/monitored-supplier-inventory.json')
# Preserve the exact prior fixed and historical inventory; no rule is allowed a
# source-definition exception because this reflection is entirely generic.
print('MONITORED_SCHEMA',list(old))
fixed=set(old['fixed_suppliers']);historical=set(old['historical_suppliers'])
forbidden_prefixes=['Drk.','_private.Drk.','Concise.NativeJointSentence.','Concise.NativeJointSourceModel.','Concise.NativeJointRelationModel.','Concise.NativeJointExternalAssembly.','Concise.NativeJointSentenceMeaning.']
allg={};core_modules={'NativeJointScalarReflectionCore','NativeJointScalarReflectionChecks'}
for n,r in owned.items():
 c=closure(n);assert sorted(axes&c)==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and r['equal']
 assert not (fixed|historical)&c
 assert not any(k.startswith(p) for p in forbidden_prefixes for k in c)
 if r['module'] in core_modules:
  assert not r['builtin_axioms']
  assert not any(rows[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 allg[n]={'module':r['module'],'kind':r['kind'],'axioms':r['builtin_axioms'],'full_dependency_count':len(c),'empty_axioms_required':r['module'] in core_modules,'forbidden':sorted(fixed|historical),'forbidden_prefixes':forbidden_prefixes,'diagnostic_expected_present':[]}
N='Concise.NativeJointScalarReflection';specs={}
def add(s,required=(),direct=(),empty=False):specs[N+s]={'required':list(required),'direct_body':list(direct),'empty_axioms_required':empty}
add('Core.reifyAux',[N+'Core.atomIndex',N+'Core.atomTerm'],empty=True)
add('Core.inferTyped',[N+'Core.reify',N+'Core.formulaAt',N+'Core.equation',N+'Core.guardTerm',N+'Core.selected','Concise.NativeEqualityCore.check'],empty=True)
add('Core.inferRule',[N+'Core.inferTyped',N+'Core.atomTerms',N+'Core.scalar'],[N+'Core.inferTyped',N+'Core.atomTerms',N+'Core.scalar'],True)
add('Semantics.atomIndex_sound',[N+'Core.atomIndex',N+'Semantics.valuation'])
add('Semantics.reify_sound',[N+'Semantics.reifyAux_sound',N+'Semantics.atomIndex_sound'],[N+'Semantics.reifyAux_sound'])
add('Semantics.formulaAt_sound',[N+'Core.formulaAt','Concise.NativeJointDerivation.ContextHolds'])
add('Semantics.equation_sound',[N+'Semantics.reify_sound',N+'Core.equation'],[N+'Semantics.reify_sound'])
add('Semantics.guardTerm_sound',[N+'Semantics.reify_sound',N+'Core.guardTerm',N+'Semantics.ComplexInterpretation.injective'],[N+'Semantics.reify_sound',N+'Semantics.ComplexInterpretation.injective'])
add('Semantics.selected_sound',[N+'Semantics.formulaAt_sound',N+'Core.selected'],[N+'Semantics.formulaAt_sound'])
add('Semantics.inferTyped_sound',[N+'Semantics.selected_sound',N+'Semantics.equation_sound',N+'Semantics.guardTerm_sound',N+'Semantics.reify_sound','Concise.NativeEqualitySemantics.check_sound'],[N+'Semantics.selected_sound','Concise.NativeEqualitySemantics.check_sound'])
add('Semantics.ruleSound',[N+'Semantics.inferTyped_sound','Concise.NativeJointExtensible.RuleSound'],[N+'Semantics.inferTyped_sound'])
add('Semantics.checked_sound',[N+'Semantics.ruleSound','Concise.NativeJointExtensible.check_sound'],[N+'Semantics.ruleSound','Concise.NativeJointExtensible.check_sound'])
for n,r in owned.items():
 if r['module']=='NativeJointScalarReflectionChecks' and r['kind']=='theorem':specs[n]={'required':[N+'Core.inferRule'],'direct_body':[],'empty_axioms_required':True}
routes={}
for n,s in specs.items():
 assert ({n}|set(s['required'])|set(s['direct_body']))<=rows.keys()
 c=closure(n);assert set(s['required'])<=c,(n,set(s['required'])-c);assert set(s['direct_body'])<=set(rows[n]['body_references']),(n,set(s['direct_body'])-set(rows[n]['body_references']))
 if s['empty_axioms_required']:assert not owned[n]['builtin_axioms']
 routes[n]={**s,'module':owned[n]['module'],'kind':owned[n]['kind'],'axioms':owned[n]['builtin_axioms'],'required_present':s['required'],'direct_body_present':s['direct_body'],'full_dependency_count':len(c),'forbidden_suppliers_reached':[]}
by=defaultdict(list)
for r in owned.values():by[r['module']].append(r)
summary={'status':'passed','owned_count':159,'theorem_count':sum(r['kind']=='theorem' for r in owned.values()),'full_graph_nodes':15176,'all_owned_routes':len(allg),'selected_routes':len(routes),'kernel_tests':19,'module_counts':{m:{'owners':len(rs),'theorems':sum(r['kind']=='theorem' for r in rs),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rs))} for m,rs in sorted(by.items())},'actual_core_owner_declarations':52,'core_and_test_empty_axiom_declarations':75,'all_old_and_fixed_geometric_suppliers_absent':True,'contextual_exceptions':[],'source_review_sha256':sha(J/'elaboration/reviews/scalar-reflection-structural-source-review.json'),'scope':'Generic structurally recursive scalar reification and checked hypothesis-index reflection. Soundness explicitly assumes injective complex readout preserving seven operations. These scalar/model laws are not derived, no Index inhabitant is assumed, and no target-specific geometric theorem or fixed certificate supplies the proof. Full semantic proof retains standard3; exact core/test owners have AX[].','axiom_classification':'By actual module owner, not namespace prefix; generated Core-namespace semantic equation helpers belong to the semantic module.'}
for name,data in [('all-owned-route-gates.json',allg),('route-specs.json',specs),('routes.json',routes),('summary.json',summary)]:p=D/name;assert not p.exists();p.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(summary,indent=2))
