from pathlib import Path
from collections import Counter
import json,hashlib,re
D=Path(__file__).resolve().parent;E=D.parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());write=lambda n,x:(D/n).write_text(json.dumps(x,indent=2)+'\n')
run=read(D/'result.json');assert run['status']=='passed' and run['exit_code']==0 and run['bound_files_unchanged'] and run['original_sources_artifacts_unchanged'] and run['all_imported_primary_artifacts_bound'];assert run['inputs_sha256']==sha(D/'inputs.json');assert run['mathlib_or_drk_modules']==[]
raw=read(D/'full-graph.json');g={r['name']:r for r in raw};owned=read(D/'owned-axioms.json')['rows'];names={r['name'] for r in owned};assert len(g)==len(raw)==1050 and len(names)==len(owned)==381;assert names==set(read(D/'compiled-inventory.json'));assert all(r['kind']!='missing' for r in raw)
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()};assert all(s<=g.keys() for s in edges.values());assert not any(r['module'].startswith(('Mathlib','Drk')) for r in raw)
forbidden_modules={'NativeJointSentence','NativeJointBooleanCountermodel','NativeJointProofChecker','NativeJointProofCodecs','NativeJointScalarReflectionCore','NativeJointScalarReflectionSemantics'}
axes={n for n,r in g.items() if r['kind']=='axiom'};assert axes=={'propext','Quot.sound'}
closures={};gates={}
for r in owned:
 n=r['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(edges[k])
 closures[n]=seen;ax=axes&seen;assert ax==set(r['builtin_axioms'])==set(r['memoized_axioms']) and r['equal'];assert not {'sorryAx','Classical.choice'}&seen
 assert not any(g[k]['module'] in forbidden_modules for k in seen),n
 gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(ax),'full_dependency_count':len(seen),'target_and_scalar_law_modules_absent':sorted(forbidden_modules),'mathlib_drk_absent':True,'classical_choice_absent':True}
N='Concise.NativeJoint';X=N+'Extensible.';C=N+'ComputationInference.';V=N+'ComputationRules.'
specs={}
def add(n,required=(),direct=(),empty=False):specs[n]={'required':list(required),'direct_body':list(direct),'empty_axioms_required':empty}
add(X+'RuleSound', [N+'Derivation.ContextHolds',N+'TypedMeaning.evalFormula'],empty=True)
add(X+'sound',[X+'RuleSound',N+'Substitution.singleFormula_sound',N+'Substitution.renameFormula_sound'],[X+'RuleSound',X+'Derivation.rec'])
add(X+'checkTyped',[X+'Derivation.rule',X+'castProof',X+'lookupHyp',N+'Derivation.shiftContext',N+'Substitution.substFormula'],[X+'Derivation.rule',X+'castProof',X+'lookupHyp'],True)
add(X+'check',[X+'checkTyped',N+'Elaboration.elaborateFormula'],[X+'checkTyped',N+'Elaboration.elaborateFormula'],True)
add(X+'check_sound',[X+'closed_sound',X+'RuleSound'],[X+'closed_sound'])
add(C+'elaborateRule',[N+'Elaboration.elaborate',N+'Elaboration.elaborateFormula',N+'Elaboration.expect'],empty=True)
add(C+'inferRule',[C+'elaborateRule',C+'conclusion'],[C+'elaborateRule',C+'conclusion'],True)
semantic=[V+n for n in ['map_nil','map_cons','sum_nil','sum_cons','ite_true','ite_false','booleanCases_sound','listInduction_sound']]
add(C+'conclusion_sound',semantic,semantic)
add(C+'inferRule_sound',[C+'conclusion_sound',C+'elaborateRule'],[C+'conclusion_sound'])
add(C+'checked_sound',[X+'check_sound',C+'inferRule_sound'],[X+'check_sound',C+'inferRule_sound'])
add(V+'listInduction_sound',[N+'Substitution.substFormula_sound',N+'Substitution.singleFormula_sound'],[N+'Substitution.substFormula_sound',N+'Substitution.singleFormula_sound'])
add(V+'booleanCases_sound',[N+'Substitution.singleFormula_sound'],[N+'Substitution.singleFormula_sound'])
for stem in ['NativeJointExtensibleChecks','NativeJointComputationChecks']:
 s=(E/(stem+'.lean')).read_text();ns='Concise.'+stem+'.'
 for n in re.findall(r'^theorem (\w+)',s,re.M):
  if n.startswith(('accepts_','rejects_','nested_rule_','unsound_rules_accept')):add(ns+n,[X+'check'],empty=True)
add(N+'ExtensibleChecks.unsound_rules_have_no_soundness',[X+'RuleSound'])
routes={}
for n,s in specs.items():
 assert n in names and set(s['required'])<=closures[n],(n,set(s['required'])-closures.get(n,set()));assert set(s['direct_body'])<=set(g[n]['body_references']),(n,set(s['direct_body'])-set(g[n]['body_references']))
 if s['empty_axioms_required']:assert not axes&closures[n],n
 routes[n]={**s,**gates[n],'required_present':s['required'],'direct_body_present':s['direct_body']}
summary={'status':'passed','source_cohort_sha256':sha(E/'source-cohort.json'),'owned_count':len(names),'owned_theorems':sum(r['kind']=='theorem' for r in owned),'modules':6,'full_graph_nodes':len(g),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in owned)),'all_owned_routes':len(gates),'selected_routes':len(routes),'no_mathlib_drk_choice_or_target_supplier':True,'module_counts':dict(Counter(r['module'] for r in owned)),'scope':'Separate six-module extensible logic and computational inference prototype. Soundness of arbitrary supplied inference is conditional on an explicit RuleSound proof in the chosen model. The provided eight computation rules meet that contract for every ScalarOps/Index. No scalar-field reflection, joint target proof, new numeral codec or packet membership is supplied.','axiom_scope':'370 declarations AX[];11 semantic proof declarations retain propext and Quot.sound. Actual computational inference/checking endpoints and computed acceptance/rejection theorems queried empty.','raw_expression_scope':'Only structural hashes, not raw expression/body preservation evidence.'}
write('all-owned-route-gates.json',gates);write('route-specs.json',specs);write('routes.json',routes);write('summary.json',summary);print(json.dumps(summary,indent=2))
