from pathlib import Path
from collections import Counter,defaultdict
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert read(D/'result.json')['status']=='passed'
raw=read(D/'full-graph.json');rows={r['name']:r for r in raw};actual=read(D/'owned-axioms.json');owned={r['name']:r for r in actual['rows']}
assert len(raw)==len(rows)==15242 and len(owned)==actual['owned_count']==48 and set(owned)==set(read(D/'compiled-inventory.json'))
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
old=read(J/'semantic-audit-v2/monitored-supplier-inventory.json');fixed=set(old['fixed_provider_names']);historical=set(old['historical_theorem_names']);forbidden=sorted(fixed|historical)
prefixes=['Drk.','_private.Drk.','Concise.NativeCompanionCore.','Concise.NativeCompanionMeaning.','Concise.NativeCompanionMembership.','Concise.NativeJointSourceModel.','Concise.NativeJointRelationModel.','Concise.NativeJointExternalAssembly.','Concise.NativeSpecificationAssembly.']
N='Concise.NativeJointCompanionCertificate';S='Concise.NativeJointScalarReflection';E='Concise.NativeJointExtensible.'
providers={N+'.'+k for k in ['certificate','accepted','existenceOrthogonal','existenceDeterminant','uniqueness','uniquenessFirst','uniquenessSecond']}
core={'NativeJointCompanionCertificate','NativeJointCompanionCertificateChecks'};allg={}
for n,r in owned.items():
 c=closure(n);assert sorted(axes&c)==sorted(r['builtin_axioms'])==sorted(r['memoized_axioms']) and r['equal']
 assert not (fixed|historical)&c,(n,sorted((fixed|historical)&c))
 assert not any(k.startswith(p) for p in prefixes for k in c),n
 if r['module'] in core:
  assert not r['builtin_axioms'];assert not any(rows[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 allg[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms']),'full_dependency_count':len(c),'empty_axioms_required':r['module'] in core,'forbidden':forbidden,'forbidden_prefixes':prefixes,'old_contextual_exceptions':[],'own_fixed_certificate_suppliers_reached':sorted(providers&c)}
specs={}
def add(s,required=(),direct=(),generic=False,empty=False):specs[N+s]={'required':list(required),'direct_body':list(direct),'generic_arbitrary_proof':generic,'empty_axioms_required':empty}
add('.sentence',[N+'.unit',N+'.companion'],[N+'.unit',N+'.companion'],empty=True)
add('.sentence_well_formed',[N+'.sentence','Concise.NativeJointSyntax.wellFormed'],empty=True)
add('.reflect',[S+'Core.RuleCode','Concise.NativeEqualityCore.Proof.ideal'],[S+'Core.RuleCode.mk','Concise.NativeEqualityCore.Proof.ideal'],empty=True)
for s in ['existenceOrthogonal','existenceDeterminant','uniquenessFirst','uniquenessSecond']:add('.'+s,[N+'.reflect'],[N+'.reflect'],empty=True)
add('.uniqueness',[N+'.uniquenessFirst',N+'.uniquenessSecond'],[N+'.uniquenessFirst',N+'.uniquenessSecond'],empty=True)
add('.certificate',[N+'.existenceOrthogonal',N+'.existenceDeterminant',N+'.uniquenessFirst',N+'.uniquenessSecond'],[N+'.existenceOrthogonal',N+'.existenceDeterminant',N+'.uniqueness'],empty=True)
add('.accepted',[N+'.certificate',N+'.sentence',E+'check',S+'Core.inferRule','Concise.NativeEqualityCore.check'],empty=True)
for s in ['wrong_coefficient_rejected','missing_unit_rejected']:add('Checks.'+s,[E+'check',S+'Core.inferRule','Concise.NativeEqualityCore.check'],empty=True)
add('Meaning.sentence_elaborates',[N+'.sentence','Concise.NativeJointElaboration.elaborateFormula'],generic=True,empty=True)
add('Meaning.sentence_meaning',[N+'Meaning.sentence_elaborates',N+'Meaning.FullCompanion','Concise.NativeJointTypedMeaning.evalFormula'],[N+'Meaning.sentence_elaborates'],generic=True,empty=True)
add('Meaning.full_of_accepted',[N+'Meaning.sentence_meaning',S+'Semantics.checked_sound',S+'Semantics.inferTyped_sound',S+'Semantics.selected_sound',S+'Semantics.guardTerm_sound',S+'Semantics.equation_sound','Concise.NativeEqualitySemantics.check_sound'],[N+'Meaning.sentence_meaning',S+'Semantics.checked_sound'],generic=True)
add('Meaning.full',[N+'Meaning.full_of_accepted',N+'.certificate',N+'.accepted'],[N+'Meaning.full_of_accepted',N+'.certificate',N+'.accepted'])
add('Complex.lifted_full',[N+'Meaning.full','Concise.NativeJointComplexRules.interpretation','Concise.NativeJointSentenceMeaning.complexOps'],[N+'Meaning.full','Concise.NativeJointComplexRules.interpretation'])
add('Complex.complex_full',[N+'Complex.lifted_full',N+'Meaning.full_of_accepted',N+'.accepted','Concise.NativeJointComplexRules.interpretation'],[N+'Complex.lifted_full'])
routes={}
for n,s in specs.items():
 assert ({n}|set(s['required'])|set(s['direct_body']))<=rows.keys(),n
 c=closure(n);assert set(s['required'])<=c,(n,'required',set(s['required'])-c);assert set(s['direct_body'])<=set(rows[n]['body_references']),(n,'direct',set(s['direct_body'])-set(rows[n]['body_references']))
 if s['generic_arbitrary_proof']:assert not providers&c,(n,providers&c)
 if s['empty_axioms_required']:assert not owned[n]['builtin_axioms']
 routes[n]={**s,'module':owned[n]['module'],'kind':owned[n]['kind'],'axioms':sorted(owned[n]['builtin_axioms']),'required_present':s['required'],'direct_body_present':s['direct_body'],'full_dependency_count':len(c),'old_forbidden_suppliers_reached':[],'own_fixed_certificate_suppliers_reached':sorted(providers&c)}
by=defaultdict(list)
for r in owned.values():by[r['module']].append(r)
summary={'status':'passed','owned_count':48,'theorem_count':sum(r['kind']=='theorem' for r in owned.values()),'full_graph_nodes':15242,'all_owned_routes':len(allg),'selected_routes':len(routes),'core_and_test_empty_axiom_owners':39,'kernel_tests':4,'module_counts':{m:{'owners':len(rs),'theorems':sum(r['kind']=='theorem' for r in rs),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rs))} for m,rs in sorted(by.items())},'all_old_and_fixed_geometric_suppliers_absent':True,'old_contextual_exceptions':[],'generic_arbitrary_proof_avoids_own_fixed_certificate':True,'source_review_sha256':sha(J/'elaboration/reviews/companion-certificate-source-review.json'),'scope':'Complete closed companion existence and whole-pair uniqueness certificate, kernel-accepted by generic typed natural deduction and scalar ideal reflection. Arbitrary accepted proof entails the same formula under explicit injective complex readout preserving seven operations. Concrete complex specialization uses the exact accepted certificate, with scalar/Lean foundations retained. This is not an accepted certificate of the full joint Specification and does not claim axiom-free complex semantics.'}
for name,data in [('all-owned-route-gates.json',allg),('route-specs.json',specs),('routes.json',routes),('summary.json',summary),('monitored-suppliers.json',{'historical':sorted(historical),'old_fixed':sorted(fixed),'own_fixed':sorted(providers),'forbidden_prefixes':prefixes})]:
 p=D/name;assert not p.exists();p.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(summary,indent=2))
