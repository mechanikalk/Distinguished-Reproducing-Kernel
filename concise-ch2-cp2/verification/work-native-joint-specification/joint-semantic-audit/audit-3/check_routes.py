"""Exact semantic scope and independent-versus-fixed supplier route policy."""
from pathlib import Path
from collections import Counter,deque
import hashlib,json,re
A=Path(__file__).resolve().parent;BASE=A.parent;J=BASE.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0
assert r['all_import_sidecars_presence_and_hashes_unchanged']
assert r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'] and r['probe_and_actual_import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw) and all(v['kind']!='missing' for v in raw)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() for es in edges.values())
assert all(edges[n]==set(v['dependencies']) for n,v in g.items()),'Raw collector omitted type/body references'
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))
assert set(owned)=={n for n,v in g.items() if v['module']=='NativeJointSpecificationMeaning'}
P='Concise.NativeJointSpecificationMeaning.';names=['raw_of_accepted','generic_of_accepted','generic','source_of_accepted','source'];assert set(owned)=={P+n for n in names}
H={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')};Spec='Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1'
# Prior independently audited source-meaning and arbitrary-code membership policies
# explicitly identify this numeric-index proof as the sole old theorem context.
prior=J/'elaboration/sentence-audit';prior2=J/'membership-audit'
old_gates=read(prior/'all-owned-route-gates.json');old_gates2=read(prior2/'all-owned-route-gates.json')
assert old_gates['Concise.NativeJointSentenceMeaning.rawHolds_sentence_iff_source']['diagnostic_expected_present']==[Spec]
assert old_gates2['Concise.NativeJointSpecificationMembership.source_of_accepted']['historical_suppliers_expected_present']==[Spec]
contexts={P+n:({Spec} if n.startswith('source') else set()) for n in names}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   q=todo.pop()
   if q not in seen:seen.add(q);todo.extend(edges[q])
  cache[n]=seen
 return cache[n]
def path(root,target):
 prev={root:None};todo=deque([root])
 while todo and target not in prev:
  n=todo.popleft()
  for key,label in [('type_references','TYPE'),('body_references','BODY'),('dependencies','DECLARATION')]:
   for q in g[n][key]:
    if q not in prev:prev[q]=(n,label);todo.append(q)
 assert target in prev;out=[];q=target
 while prev[q] is not None:
  n,label=prev[q];out.append({'from':n,'edge':label,'to':q});q=n
 return list(reversed(out))
C='Concise.NativeJointSpecificationCertificate.';SA='Concise.NativeJointSpecificationStructuralAccepted.';CC='Concise.NativeJointCompositionalCertificate.'
literal='Concise.NativeJointSpecificationLiteral.certificate'
fixed_modules={'NativeJointSpecificationLiteral','NativeJointSpecificationStructuralAccepted'}|{v['module'] for v in g.values() if v['module'].startswith('NativeJointCompositional')}
fixed_named={C+'certificate',C+'accepted',SA+'accepted',SA+'boolean_accepted',CC+'accepted',CC+'emitted_root_accepted',CC+'exact_raw_certificate',literal}
rule_alias='Concise.NativeJointSpecificationLiteral.RuleCode'
assert g[rule_alias]['kind']=='definition' and not g[rule_alias]['type_references']
assert set(g[rule_alias]['body_references'])=={'Sum','Concise.NativeJointCombinedCore.RuleCode','Concise.NativeJointFiniteInference.RuleCode'}
fixed_all=({n for n,v in g.items() if v['module'] in fixed_modules}|fixed_named)-{rule_alias}
fixed_leaf_names={n for n in g if n.startswith('Concise.') and n.rsplit('.',1)[-1] in {'accepted','certificate','code_accepted','full','complex_full','fields_unique','relation_unique'}}
independent=[P+n for n in ['raw_of_accepted','generic_of_accepted','source_of_accepted']]
required={
 P+'raw_of_accepted':{'Concise.NativeJointBooleanChecker.check_sound','Concise.NativeJointFiniteAdjointCertificateMeaning.rules_sound'},
 P+'generic_of_accepted':{P+'raw_of_accepted','Concise.NativeJointSentenceStaged.elaborates','Concise.NativeJointGenericSentence.eval_sentence_iff'},
 P+'generic':{P+'generic_of_accepted',C+'certificate',C+'accepted',SA+'accepted',CC+'accepted',CC+'exact_raw_certificate',literal},
 P+'source_of_accepted':{P+'raw_of_accepted','Concise.NativeJointSentenceMeaning.rawHolds_sentence_iff_source','Concise.NativeJointComplexRules.interpretation'},
 P+'source':{P+'source_of_accepted',C+'certificate',C+'accepted',SA+'accepted',CC+'accepted',CC+'exact_raw_certificate',literal},
}
direct={P+'raw_of_accepted':required[P+'raw_of_accepted'],P+'generic_of_accepted':required[P+'generic_of_accepted'],P+'generic':{P+'generic_of_accepted',C+'certificate',C+'accepted'},P+'source_of_accepted':required[P+'source_of_accepted'],P+'source':{P+'source_of_accepted',C+'certificate',C+'accepted'}}
gates={};paths={};nodechecks={n for n in g if re.fullmatch(re.escape(CC)+r'cAccepted\d+',n)};assert len(nodechecks)==569
for n,row in owned.items():
 c=closure(n);expected=contexts[n];assert H&c==expected,(n,sorted((H&c)-expected),sorted(expected-(H&c)))
 assert row['equal'] and set(row['builtin_axioms'])==set(row['memoized_axioms'])==axes&c
 assert required[n]<=c,(n,required[n]-c);assert direct[n]<=set(g[n]['body_references']),(n,direct[n]-set(g[n]['body_references']))
 if n in independent:
  assert not c&fixed_all,(n,sorted(c&fixed_all));assert not c&fixed_leaf_names,(n,sorted(c&fixed_leaf_names))
 else:assert nodechecks<=c,(n,len(nodechecks-c))
 if n in [P+'raw_of_accepted',P+'generic_of_accepted',P+'generic']:
  assert 'Concise.NativeJointScalarReflectionSemantics.ComplexInterpretation' in g[n]['type_references']
 if n.startswith(P+'source'):
  assert 'Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted' in g[n]['type_references']
 gates[n]={'kind':row['kind'],'module':row['module'],'axioms':sorted(axes&c),'dependency_count':len(c),'old_drk_theorems_expected':sorted(expected),'old_drk_theorems_forbidden':sorted(H-expected),'required_present':sorted(required[n]),'direct_body_required_present':sorted(direct[n]),'arbitrary_certificate_independent':n in independent,'literal_module_rule_type_alias_present':rule_alias in c,'fixed_providers_present':sorted(c&fixed_named),'actual_compositional_node_checks':len(c&nodechecks),'complex_interpretation_explicit':n in [P+'raw_of_accepted',P+'generic_of_accepted',P+'generic'],'source_admission_explicit':n.startswith(P+'source')}
 paths[n]={q:path(n,q) for q in sorted(required[n]|expected)}
source_equiv='Concise.NativeJointSentenceMeaning.rawHolds_sentence_iff_source';assert H&closure(source_equiv)=={Spec}
assert not closure(source_equiv)&fixed_all
headers=re.findall(r'^theorem\s+(\w+)',(BASE/'imports/NativeJointSpecificationMeaning.lean').read_text(),re.M);assert headers==names
policy_sources={str(p):sha(p) for p in [prior/'check_routes.py',prior/'all-owned-route-gates.json',prior2/'check_routes.py',prior2/'all-owned-route-gates.json']}
summary={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'full_graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'actual_imported_modules':r['actual_imported_modules'],'import_sidecar_present_count':r['import_sidecar_present_count'],'import_sidecar_absent_count':r['import_sidecar_absent_count'],'all_import_sidecars_presence_and_hashes_unchanged':r['all_import_sidecars_presence_and_hashes_unchanged'],'monitored_old_drk_theorems':len(H),'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values())),'arbitrary_certificate_independent_owners':len(independent),'permitted_literal_module_type_alias':rule_alias,'permitted_alias_body':['Sum','Concise.NativeJointCombinedCore.RuleCode','Concise.NativeJointFiniteInference.RuleCode'],'fixed_corollaries':2,'actual_compositional_node_checks_per_fixed_corollary':len(nodechecks),'source_equivalence_old_context':[Spec],'Mathlib_retained':True,'ComplexInterpretation_retained':True,'source_admission_retained':True,'axioms_retained':sorted(axes),'audit_result_sha256':sha(A/'result.json'),'inputs_sha256':sha(A/'inputs.json'),'prior_exact_context_policy_sources':policy_sources,'scope':'Complete fixed raw joint certificate entails generic interpreted sentence under ComplexInterpretation, and original source unique Specification under source admission. The three arbitrary-certificate soundness theorems exclude fixed certificate/acceptance suppliers. Only the original Specification numeric-index helper remains among old Drk theorem suppliers, confined to source statements. This is semantic proof closure in the existing complex model, not a primitive datum construction or elimination of scalar/logic/Mathlib foundations.','main_written':False,'original_written':False}
for f,o in [('context-policy-provenance.json',policy_sources),('all-owned-route-gates.json',gates),('route-paths.json',paths),('summary.json',summary)]:assert not (A/f).exists();write(A/f,o)
print(json.dumps(summary,indent=2))
