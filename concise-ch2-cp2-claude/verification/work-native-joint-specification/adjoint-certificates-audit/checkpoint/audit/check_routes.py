from pathlib import Path
from collections import Counter,defaultdict
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert read(D/'result.json')['status']=='passed';raw=read(D/'full-graph.json');rows={r['name']:r for r in raw};actual=read(D/'owned-axioms.json');owned={r['name']:r for r in actual['rows']}
assert len(raw)==len(rows)==15400 and len(owned)==actual['owned_count']==84 and set(owned)==set(read(D/'compiled-inventory.json'))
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
old=read(J/'semantic-audit-v2/monitored-supplier-inventory.json');fixed=set(old['fixed_provider_names']);historical=set(old['historical_theorem_names'])
extra={'Concise.NativeJointComplexRules.checked_sentence_implies_source'};forbidden=sorted(fixed|historical|extra)
prefixes=['Drk.','_private.Drk.','Concise.NativeCompanion','Concise.NativeAdjointKernel','Concise.NativeExpansion','Concise.NativeJointCompanionCertificate','Concise.NativeJointSourceModel.','Concise.NativeJointRelationModel.','Concise.NativeJointExternalAssembly.','Concise.NativeSpecificationAssembly.']
N='Concise.NativeJointAdjointCertificate';F='Concise.NativeJointFiniteAdjointCertificate';B='Concise.NativeJointCertificateBuilders';S='Concise.NativeJointScalarReflection';E='Concise.NativeJointExtensible.'
Araw={N+'.'+k for k in ['certificate','branch','scalarStep','movedLabel','movedArgument']};Asemantic={N+'.accepted',N+'Meaning.full',N+'Complex.lifted_full',N+'Complex.complex_full'}
Fraw={F+'.'+k for k in ['certificate','finiteStep','rowProof','weightedPointwise','fusion']};Fsemantic={F+'.accepted',F+'Meaning.full',F+'Complex.lifted_full'};providers=Araw|Asemantic|Fraw|Fsemantic
core={'NativeJointCertificateBuilders','NativeJointAdjointCertificate','NativeJointAdjointCertificateChecks','NativeJointFiniteAdjointCertificate','NativeJointFiniteAdjointCertificateChecks'}
allg={}
for n,r in owned.items():
 c=closure(n);assert sorted(axes&c)==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and r['equal'];assert not (fixed|historical|extra)&c
 assert not any(k.startswith(p) for p in prefixes for k in c),n
 m=r['module'];allowed=set();direction='generic-definition-or-interpretation'
 if m in {'NativeJointAdjointCertificate','NativeJointAdjointCertificateChecks'} or n in {N+'Meaning.full',N+'Complex.lifted_full',N+'Complex.complex_full'}:allowed=Araw|Asemantic;direction='pointwise-checked-certificate'
 if m in {'NativeJointFiniteAdjointCertificate','NativeJointFiniteAdjointCertificateChecks'} or n in {F+'Meaning.full',F+'Complex.lifted_full'}:allowed=Fraw|Fsemantic|Araw;direction='finite-checked-certificate-with-pointwise-raw-proof'
 assert not (providers-allowed)&c,(n,'unexpected fixed supplier',sorted((providers-allowed)&c))
 if m=='NativeJointCertificateBuilders':assert not any(k.startswith((N,F)) for k in c),n
 if m in core:
  assert not r['builtin_axioms'];assert not any(rows[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 allg[n]={'module':m,'kind':r['kind'],'axioms':sorted(r['builtin_axioms']),'full_dependency_count':len(c),'empty_axioms_required':m in core,'forbidden':forbidden,'forbidden_prefixes':prefixes,'old_contextual_exceptions':[],'direction':direction,'new_fixed_suppliers_allowed':sorted(allowed),'new_fixed_suppliers_forbidden':sorted(providers-allowed),'new_fixed_suppliers_reached':sorted(providers&c)}
specs={}
def add(n,req=(),direct=(),generic=False,empty=False):specs[n]={'required':list(req),'direct_body':list(direct),'generic_fixed_independence':generic,'empty_axioms_required':empty}
add(B+'.mapRule',[E+'Proof.rule'],empty=True,generic=True)
add(B+'.instantiate',['Concise.NativeJointElaboration.elaborateFormula','Concise.NativeJointElaboration.expect','Concise.NativeJointSubstitution.substFormula'],['Concise.NativeJointElaboration.elaborateFormula','Concise.NativeJointElaboration.expect','Concise.NativeJointSubstitution.substFormula'],True,True)
add(B+'.specialize',[B+'.instantiate',E+'Proof.allElim'],[B+'.instantiate',E+'Proof.allElim'],True,True)
add(N+'.sentence',[N+'.equation',N+'.kernel',N+'.applyAdjoint'],empty=True)
add(N+'.sentence_well_formed',[N+'.sentence','Concise.NativeJointSyntax.wellFormed'],empty=True)
add(N+'.scalarStep',['Concise.NativeEqualityCore.kernelProof','Concise.NativeEqualityCore.Proof.ideal','Concise.NativeJointNormalizationInference.normalizedFormula'],['Concise.NativeEqualityCore.kernelProof','Concise.NativeEqualityCore.Proof.ideal'],empty=True)
add(N+'.certificate',[N+'.scalarStep','Concise.NativeJointComputationInference.RuleCode.booleanCases'],[N+'.branch','Concise.NativeJointComputationInference.RuleCode.booleanCases'],empty=True)
add(N+'.accepted',[N+'.certificate','Concise.NativeJointCombinedCore.check',S+'Core.inferRule','Concise.NativeEqualityCore.check'],[N+'.certificate'],empty=True)
add(N+'Checks.missing_adjoint_rejected',['Concise.NativeJointCombinedCore.check',N+'.certificate'],empty=True)
for n in [N,F]:
 add(n+'Meaning.sentence_elaborates',[n+'.sentence','Concise.NativeJointElaboration.elaborateFormula'],generic=True,empty=True)
 add(n+'Meaning.sentence_meaning',[n+'Meaning.sentence_elaborates','Concise.NativeJointTypedMeaning.evalFormula'],[n+'Meaning.sentence_elaborates'],True,True)
 add(n+'Meaning.rules_sound',[S+'Semantics.ruleSound','Concise.NativeJointNormalizationInference.inferRule_sound','Concise.NativeJointComputationInference.inferRule_sound'],generic=True)
 add(n+'Meaning.full_of_accepted',[n+'Meaning.sentence_meaning',n+'Meaning.rules_sound',E+'check_sound','Concise.NativeEqualitySemantics.check_sound'],[n+'Meaning.sentence_meaning',n+'Meaning.rules_sound',E+'check_sound'],True)
 add(n+'Meaning.full',[n+'Meaning.full_of_accepted',n+'.certificate',n+'.accepted'],[n+'Meaning.full_of_accepted',n+'.certificate',n+'.accepted'])
 add(n+'Complex.lifted_full',[n+'Meaning.full','Concise.NativeJointComplexRules.interpretation','Concise.NativeJointSentenceMeaning.complexOps'],[n+'Meaning.full','Concise.NativeJointComplexRules.interpretation'])
add(N+'Complex.complex_full',[N+'Complex.lifted_full',N+'.accepted'],[N+'Complex.lifted_full'])
add(F+'.sentence',[F+'.equation','Concise.NativeJointSyntax.Term.map','Concise.NativeJointSyntax.Term.sum'],empty=True)
add(F+'.sentence_well_formed',[F+'.sentence','Concise.NativeJointSyntax.wellFormed'],empty=True)
add(F+'.weightedPointwise',[B+'.specialize',B+'.mapRule',N+'.certificate',E+'Proof.eqSubst'],[B+'.specialize',B+'.mapRule',N+'.certificate',E+'Proof.eqSubst'],empty=True)
add(F+'.finiteStep',['Concise.NativeJointFiniteInference.RuleCode.sumMap','Concise.NativeJointFiniteInference.RuleCode.sumCongruence',F+'.weightedPointwise'],['Concise.NativeJointFiniteInference.RuleCode.sumMap','Concise.NativeJointFiniteInference.RuleCode.sumCongruence',F+'.rowProof'],empty=True)
add(F+'.certificate',[F+'.finiteStep',N+'.certificate',B+'.specialize'],[F+'.finiteStep'],empty=True)
add(F+'.accepted',[F+'.certificate',N+'.certificate',E+'check','Concise.NativeJointFiniteInference.inferRule','Concise.NativeEqualityCore.check'],[F+'.certificate'],empty=True)
add(F+'Checks.missing_pointwise_rejected',[E+'check','Concise.NativeJointFiniteInference.inferRule'],empty=True)
routes={}
for n,s in specs.items():
 assert ({n}|set(s['required'])|set(s['direct_body']))<=rows.keys(),n
 c=closure(n);assert set(s['required'])<=c,(n,'required',set(s['required'])-c);assert set(s['direct_body'])<=set(rows[n]['body_references']),(n,'direct',set(s['direct_body'])-set(rows[n]['body_references']))
 if s['generic_fixed_independence']:assert not providers&c,(n,providers&c)
 if s['empty_axioms_required']:assert not owned[n]['builtin_axioms']
 routes[n]={**s,'module':owned[n]['module'],'kind':owned[n]['kind'],'axioms':sorted(owned[n]['builtin_axioms']),'required_present':s['required'],'direct_body_present':s['direct_body'],'full_dependency_count':len(c),'old_forbidden_suppliers_reached':[],'new_fixed_suppliers_reached':sorted(providers&c)}
by=defaultdict(list)
for r in owned.values():by[r['module']].append(r)
summary={'status':'passed','owned_count':84,'theorem_count':sum(r['kind']=='theorem' for r in owned.values()),'full_graph_nodes':15400,'all_owned_routes':len(allg),'selected_routes':len(routes),'core_and_test_empty_axiom_owners':61,'kernel_tests':6,'module_counts':{m:{'owners':len(rs),'theorems':sum(r['kind']=='theorem' for r in rs),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rs))} for m,rs in sorted(by.items())},'old_contextual_exceptions':[],'all_old_fixed_and_historical_suppliers_absent':True,'generic_arbitrary_proof_avoids_all_new_fixed_providers':True,'finite_uses_pointwise_raw_proof_without_its_acceptance_or_semantic_target_theorem':True,'source_review_sha256':sha(J/'elaboration/reviews/adjoint-finite-certificate-source-review.json'),'scope':'Two complete closed raw certificates: arbitrary-matrix adjoint identity for both kernel faces, and literal mapped-row finite weighted-sum equality. Generic accepted-proof semantics uses explicit complex interpretation; fixed finite proof rechecks pointwise raw proof under its binder rather than importing a target theorem. Total inverse retains singular values as defined; no analytic domain theorem is asserted. Scalar/Lean foundations remain and no full joint Specification certificate is claimed.'}
for name,data in [('all-owned-route-gates.json',allg),('route-specs.json',specs),('routes.json',routes),('summary.json',summary),('monitored-suppliers.json',{'historical':sorted(historical),'old_fixed':sorted(fixed),'extra_forbidden':sorted(extra),'pointwise_raw':sorted(Araw),'pointwise_accepted_semantics':sorted(Asemantic),'finite_raw':sorted(Fraw),'finite_accepted_semantics':sorted(Fsemantic),'forbidden_prefixes':prefixes})]:
 p=D/name;assert not p.exists();p.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(summary,indent=2))
