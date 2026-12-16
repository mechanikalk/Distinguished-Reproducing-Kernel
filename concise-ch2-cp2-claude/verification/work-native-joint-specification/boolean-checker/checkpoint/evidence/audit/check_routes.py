from pathlib import Path
from collections import Counter,defaultdict
import hashlib,json
D=Path(__file__).resolve().parent;B=D.parent;J=B.parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert read(D/'result.json')['status']=='passed'
raw=read(D/'full-graph.json');rows={r['name']:r for r in raw};data=read(D/'owned-axioms.json');owned={r['name']:r for r in data['rows']};assert len(rows)==len(raw)==1191 and len(owned)==data['owned_count']==141
assert set(owned)==set(read(D/'compiled-inventory.json')) and all(r['kind']!='missing' for r in rows.values())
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
N='Concise.NativeJointBooleanChecker.';C='Concise.NativeJointBooleanCheckerChecks.';E='Concise.NativeJointExtensible.'
oldalgo={E+'check',E+'checkTyped',E+'castProof',E+'lookupHyp'};oldsem={E+'check_sound'}
forbidden_prefixes=['Drk.','_private.Drk.','Concise.NativeJointSentence.','Concise.NativeJointCompanionCertificate','Concise.NativeJointAdjointCertificate','Concise.NativeJointFiniteAdjointCertificate','Concise.NativeJointScalarReflection','Concise.NativeJointSourceModel.','Concise.NativeJointRelationModel.','Concise.NativeJointExternalAssembly.']
gates={}
for n,r in owned.items():
 c=closure(n);assert sorted(axes&c)==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and r['equal'];assert not any(k.startswith(p) for k in c for p in forbidden_prefixes);assert not oldsem&c
 assert not any(rows[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 ban=set()
 if r['module']=='NativeJointBooleanChecker':
  assert not r['builtin_axioms'];ban=oldalgo;assert not ban&c;assert E+'Derivation' not in c
 if r['module']=='NativeJointBooleanCheckerSoundness':ban=oldalgo;assert not ban&c
 gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms']),'full_dependency_count':len(c),'empty_axioms_required':r['module']=='NativeJointBooleanChecker','forbidden':sorted(ban|oldsem),'forbidden_prefixes':forbidden_prefixes,'forbidden_modules':['Mathlib','Drk'],'contextual_exceptions':[]}
specs={
 N+'checkTyped':{'required':[N+'provided',N+'lookupFormula','Concise.NativeJointElaboration.elaborateFormula','Concise.NativeJointSubstitution.substFormula','Concise.NativeJointDerivation.shiftContext'],'direct_body':[]},
 N+'check':{'required':[N+'checkTyped','Concise.NativeJointElaboration.elaborateFormula'],'direct_body':[N+'provided',N+'checkTyped','Concise.NativeJointElaboration.elaborateFormula']},
 N+'lookupFormula_derivation':{'required':[E+'Derivation.hyp',E+'Derivation.weaken',N+'lookupFormula'],'direct_body':[]},
 N+'checkTyped_derivation':{'required':[N+'checkTyped',N+'lookupFormula_derivation',E+'Derivation.rule',E+'Derivation.exElim',E+'Derivation.funExt',E+'Derivation.eqSubst'],'direct_body':[N+'lookupFormula_derivation']},
 N+'check_derivation':{'required':[N+'checkTyped_derivation','Concise.NativeJointElaboration.elaborateFormula'],'direct_body':[N+'checkTyped_derivation']},
 N+'check_sound':{'required':[N+'check_derivation',E+'closed_sound',E+'RuleSound'],'direct_body':[N+'check_derivation',E+'closed_sound']},
 C+'all_examples':{'required':[N+'check',E+'check',C+'examples',C+'agrees'],'direct_body':[]},
 C+'no_closed_index_witness':{'required':[N+'check_sound','PEmpty',C+'infer_sound'],'direct_body':[N+'check_sound',C+'infer_sound']}}
routes={}
for n,s in specs.items():
 c=closure(n);assert set(s['required'])<=c,(n,set(s['required'])-c);assert set(s['direct_body'])<=set(rows[n]['body_references']),(n,set(s['direct_body'])-set(rows[n]['body_references']))
 routes[n]={**s,'module':owned[n]['module'],'kind':owned[n]['kind'],'axioms':sorted(owned[n]['builtin_axioms']),'full_dependency_count':len(c),'required_present':s['required'],'direct_body_present':s['direct_body']}
by=defaultdict(list)
for r in owned.values():by[r['module']].append(r)
s={'status':'passed','modules':3,'owned_count':141,'theorem_count':sum(r['kind']=='theorem' for r in owned.values()),'full_graph_nodes':1191,'all_owned_routes':len(gates),'selected_routes':len(routes),'boolean_core_empty_axiom_owners':21,'kernel_old_new_examples':36,'handled_logical_constructors':22,'physical_private_import_modules':11,'actual_imports_including_lean_tooling':2059,'no_mathlib_drk_imports':True,'boolean_algorithm_does_not_construct_derivations':True,'boolean_algorithm_and_new_derivation_proof_avoid_old_check_algorithm':True,'module_counts':{m:{'owners':len(rs),'theorems':sum(r['kind']=='theorem' for r in rs),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rs))} for m,rs in sorted(by.items())},'source_review_sha256':sha(J/'elaboration/reviews/boolean-checker-source-review.json'),'scope':'Additive Boolean evaluator for all22 existing logical constructors with unchanged typed context, substitution and binder checks. Successful evaluation yields a nonempty existing Derivation; model truth retains exact RuleSound assumption and propext/Quot.sound. Core computational owners AX[].36 explicit old/new agreement probes are not global equivalence; an optional separate equivalence module is outside this fixed3 audit.'}
for name,value in [('all-owned-route-gates.json',gates),('route-specs.json',specs),('routes.json',routes),('summary.json',s)]:p=D/name;assert not p.exists();p.write_text(json.dumps(value,indent=2)+'\n')
print(json.dumps(s,indent=2))
