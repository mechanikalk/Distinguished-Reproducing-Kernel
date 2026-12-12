from pathlib import Path
from collections import Counter,deque
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'elaboration/rule-audit';O=Path(__file__).resolve().parent;A=R/'verification/native-finite-expansion-canonical-checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(D/'result.json');i=read(D/'inputs.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_imported_primary_artifacts_bound'];assert r['inputs_sha256']==sha(D/'inputs.json') and r['command']==i['command'] and '-DwarningAsError=true' in r['command']
for p,h in i['files'].items():assert sha(Path(p))==h,p
z=read(D/'resolved-import-artifacts.json');assert not z['missing'] and len(z['rows'])==5569
for x in z['rows']:assert sha(Path(x['artifact']))==x['sha256']==i['files'][x['artifact']]
g={x['name']:x for x in read(D/'full-graph.json')};owned=read(D/'owned-axioms.json')['rows'];names={x['name'] for x in owned};assert len(g)==18411 and len(names)==len(owned)==185 and names==set(read(D/'compiled-inventory.json'))
H={x['name'] for x in read(A/'historical-supplier-inventory.json')}|{x['name'] for x in read(D/'historical-supplier-inventory.json')};F=set(read(A/'fixed-supplier-inventory.json'));assert len(H)==323 and len(F)==27
num='Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1';context='Concise.NativeJointComplexRules.checked_sentence_implies_source';cl={};gates={}
for x in owned:
 n=x['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(set(g[k]['dependencies'])|set(g[k]['type_references'])|set(g[k]['body_references']))
 cl[n]=seen;ax={k for k in seen if g[k]['kind']=='axiom'};assert ax==set(x['builtin_axioms'])==set(x['memoized_axioms']) and x['equal'];assert ax<={'propext','Quot.sound','Classical.choice'}
 expected={num} if n==context else set();assert seen&H==expected,(n,seen&H);assert not seen&F
 if x['module']!='NativeJointComplexRules':assert not any(g[k]['module'].startswith(('Mathlib','Drk')) for k in seen),n
 if x['module']=='NativeJointCombinedCore':assert not ax
 gates[n]={'module':x['module'],'kind':x['kind'],'axioms':sorted(ax),'required':[],'forbidden':sorted(H|F),'diagnostic_expected_present':sorted(expected),'full_dependency_count':len(seen),'fixed_certificate_independence':True}
assert Counter(','.join(sorted(x['builtin_axioms']))or'none' for x in owned)=={'none':165,'Quot.sound,propext':8,'Classical.choice,Quot.sound,propext':12}
pre='Concise.'
def N(ns,n):return pre+ns+'.'+n
spec={}
def route(ns,n,required):spec[N(ns,n)]={'required':[N(a,b) for a,b in required],'diagnostic_expected_present':[num] if N(ns,n)==context else [],'fixed_certificate_independence':True}
route('NativeJointReduction','reduce',[('NativeJointSubstitution','substTerm'),('NativeJointSubstitution','single')])
route('NativeJointReduction','reduce_sound',[('NativeJointSubstitution','singleTerm_sound')])
route('NativeJointNormalization','normalize',[('NativeJointReduction','reduce'),('NativeJointNormalization','mapChildren')])
route('NativeJointNormalization','normalize_sound',[('NativeJointReduction','reduce_sound'),('NativeJointNormalization','mapChildren_sound')])
route('NativeJointNormalization','normalizeIter_sound',[('NativeJointNormalization','normalize_sound')])
route('NativeJointNormalization','normalizeFormula_sound',[('NativeJointNormalization','normalizeIter_sound')])
route('NativeJointNormalizationInference','elaborateRule',[('NativeJointElaboration','elaborate'),('NativeJointElaboration','elaborateFormula')])
route('NativeJointNormalizationInference','inferRule',[('NativeJointNormalizationInference','elaborateRule'),('NativeJointNormalizationInference','conclusion')])
route('NativeJointNormalizationInference','normalizedFormula',[('NativeJointElaboration','elaborateFormula'),('NativeJointNormalization','normalizeFormula'),('NativeJointElaboration','eraseFormula')])
route('NativeJointNormalizationInference','normalizedTerm',[('NativeJointElaboration','elaborate'),('NativeJointNormalization','normalizeIter'),('NativeJointElaboration','eraseTerm')])
route('NativeJointNormalizationInference','conclusion_sound',[('NativeJointNormalization','normalizeIter_sound'),('NativeJointNormalization','normalizeFormula_sound')])
route('NativeJointNormalizationInference','inferRule_sound',[('NativeJointNormalizationInference','conclusion_sound')])
route('NativeJointNormalizationInference','checked_sound',[('NativeJointExtensible','check_sound'),('NativeJointNormalizationInference','inferRule_sound')])
route('NativeJointRuleUnion','infer',[])
route('NativeJointRuleUnion','sound',[('NativeJointRuleUnion','infer')])
route('NativeJointCombinedCore','inferRule',[('NativeJointRuleUnion','infer'),('NativeJointScalarReflectionCore','inferRule'),('NativeJointNormalizationInference','inferRule'),('NativeJointComputationInference','inferRule')])
route('NativeJointCombinedCore','check',[('NativeJointExtensible','check'),('NativeJointCombinedCore','inferRule')])
route('NativeJointComplexRules','interpretation',[('NativeJointSentenceMeaning','complexOps')])
route('NativeJointComplexRules','rules_sound',[('NativeJointScalarReflectionSemantics','ruleSound'),('NativeJointNormalizationInference','inferRule_sound'),('NativeJointComputationInference','inferRule_sound'),('NativeJointRuleUnion','sound')])
route('NativeJointComplexRules','checked_sound',[('NativeJointExtensible','check_sound'),('NativeJointComplexRules','rules_sound')])
route('NativeJointComplexRules','checked_sentence_implies_source',[('NativeJointComplexRules','checked_sound'),('NativeJointSentenceMeaning','rawHolds_sentence_iff_source')])
for n,p in spec.items():
 assert n in names;assert set(p['required'])<=cl[n],(n,set(p['required'])-cl[n])
 assert not any(g[k]['module'] in {'NativeJointNormalizationChecks','NativeJointScalarReflectionChecks','NativeJointComputationChecks','NativeJointComputationSemanticsChecks'} or g[k]['module'].startswith(('NativeJointCompanionCertificate','NativeJointAdjointCertificate')) for k in cl[n]),n
 p['full_dependency_count']=len(cl[n]);p['axioms']=gates[n]['axioms']
assert len(spec)==21
paths={}
q=deque([(context,[context])]);seen=set()
while q:
 n,p=q.popleft()
 if n in seen:continue
 seen.add(n)
 if n==num:paths[context]=p;break
 for k in set(g[n]['dependencies'])|set(g[n]['type_references'])|set(g[n]['body_references']):q.append((k,p+[k]))
assert paths
fs=['Audit.lean','run.py','inputs.json','result.json','full-graph.json','owned-axioms.json','compiled-inventory.json','historical-supplier-inventory.json','resolved-import-artifacts.json']
out={'status':'passed-independent-auditor-policy-review','unresolved':[],'review_helper_sha256':sha(Path(__file__)),'reviewed_sha256':{str((D/n).relative_to(R)):sha(D/n) for n in fs},'source_review_sha256':{str((J/'elaboration/reviews'/n).relative_to(R)):sha(J/'elaboration/reviews'/n) for n in ['normalization-source-review.json','combined-rule-source-review.json']},'bound_files_rehashed':len(i['files']),'imported_artifacts':5569,'owned_count':185,'all_owned_routes':gates,'selected_routes':spec,'selected_route_count':21,'ordinary_selected_routes':20,'diagnostic_selected_routes':1,'exact_context_paths':paths,'non_ComplexRules_173_no_Mathlib_Drk_closure':True,'CombinedCore3_empty_axioms':True,'axiom_distribution':{'empty':165,'propext_Quot':8,'standard3':12},'all27_fixed_absent':True,'scope':'Independent static collector/runner review and fresh Python replay over the complete exported TYPE/BODY/dependency union. No duplicate Lean audit. Generic normalization is sound for every operation structure; scalar reflection uses explicit complex interpretation. The sole original context is the Specification numeric helper in the conditional accepted-joint-sentence consequence. No whole-joint acceptance, datum-derived scalar foundations, or primitive classification claimed.'}
p=O/'rule-audit-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
