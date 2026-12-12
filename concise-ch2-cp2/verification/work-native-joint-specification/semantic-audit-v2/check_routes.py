from pathlib import Path
from collections import Counter,deque
import json,hashlib
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];A=R/'verification/native-finite-expansion-canonical-checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());write=lambda p,v:p.write_text(json.dumps(v,indent=2)+'\n')
run=read(D/'result.json');assert run['status']=='passed' and run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['all_imported_primary_artifacts_bound'];assert run['inputs_sha256']==sha(D/'inputs.json')
raw=read(D/'full-graph.json');g={r['name']:r for r in raw};assert len(g)==len(raw)==17616 and all(dep in g for r in raw for dep in r['dependencies'])
ax=read(D/'owned-axioms.json');owned={r['name']:r for r in ax['rows']};assert ax['status']=='passed' and len(owned)==ax['owned_count']==95
expressions=read(D/'owned-expressions.json');assert {r['name'] for r in expressions}==owned.keys();assert all(r['type_expr']!='MISSING' for r in expressions)
H={r['name'] for r in read(A/'historical-supplier-inventory.json')}|{r['name'] for r in read(D/'historical-supplier-inventory.json')};F=set(read(A/'fixed-supplier-inventory.json'));assert len(H)==323 and len(F)==27
Spec='Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1';Rels='Concise.NativeJointRelationModel.';External='Concise.NativeJointExternalAssembly.sentence_of_accepted'
contexts={Rels+n:[Spec] for n in ['relation_iff','relation_sourceOutput_iff','relation_toRaw_iff','sentence_iff','uniqueOutput_iff']}
contexts[External]=sorted([Spec,'Drk.FPL.GeneratedSectionPresentations.expansion_nonempty','Drk.FPL.KernelSectionTransport.pullback._proof_1','Drk.FPL.KernelSectionTransport.pullback._proof_2'])
cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n not in seen:seen.add(n);todo+=g[n]['dependencies']
  cache[root]=seen
 return cache[root]
def path(root,target):
 q=deque([root]);prev={root:None}
 while q and target not in prev:
  n=q.popleft()
  for label,key in [('TYPE','type_references'),('BODY','body_references'),('DECLARATION','dependencies')]:
   for m in g[n][key]:
    if m not in prev:prev[m]=(n,label);q.append(m)
 assert target in prev,(root,target)
 out=[];cur=target
 while prev[cur] is not None:
  n,label=prev[cur];out.append({'from':n,'edge':label,'to':cur});cur=n
 return list(reversed(out))
owner_results={};policy={};paths={}
for n,row in owned.items():
 reached=closure(n);expected=set(contexts.get(n,[]));assert reached&H==expected,(n,sorted(reached&H));assert not reached&F,n;assert row['equal'] and sorted(row['builtin_axioms'])==sorted(row['memoized_axioms']) and set(row['builtin_axioms'])<={'propext','Quot.sound','Classical.choice'}
 kind='external-finite-presentation-existence-and-definition-fields' if n==External else ('source-specification-numeric-index' if expected else 'none')
 policy[n]={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms']),'forbidden':sorted(H|F),'diagnostic_expected_present':sorted(expected),'diagnostic_kind':kind,'fixed_certificate_independence':True,'fixed_suppliers_expected_present':[]}
 owner_results[n]={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms']),'full_dependency_count':len(reached),'forbidden_absent':sorted((H|F)-expected),'diagnostic_suppliers_reached':sorted(expected),'diagnostic_kind':kind,'fixed_suppliers_reached':[]}
 if expected:paths[n]={target:path(n,target) for target in sorted(expected)}
Rows='Concise.NativeSectionRows.';S='Concise.NativeJointSourceModel.'
direct={
 Rows+'sumWith_eq_linearCombination':[Rows+'sumWith',Rows+'coefficients'],
 Rows+'coefficients_surjective':[Rows+'coefficients',Rows+'pointOf_pairOf'],
 Rows+'generated_iff_mem':[Rows+'rowSection_eq_linearCombination',Rows+'coefficients_surjective'],
 Rows+'pairGenerated_iff_mem':[Rows+'generated_iff_mem',Rows+'rowSection_apply'],
 Rows+'all_rows_iff_all_expansions':[Rows+'rows_of_expansion',Rows+'expansionOfRows'],
 Rows+'all_pair_rows_iff_all_expansions':[Rows+'rows_of_expansion',Rows+'expansionOfRows',Rows+'pairSumWith_eq_linearCombination'],
 S+'generated_toRaw':[Rows+'pairGenerated_iff_mem'],
 S+'content_mem':[Rows+'pairGenerated_iff_mem'],
 S+'toRaw_toSource':[Rows+'pairOf_pointOf'],
 S+'toSource_toRaw':[S+'state_ext',Rows+'pointOf_pairOf'],
 S+'admitted_iff':[S+'kernel_condition_iff',S+'direction_condition_iff','Concise.NativeFrameKernelMeaning.phase_unit_iff'],
 S+'toRaw_toSourceOutput':[S+'toRaw_toSource'],
 S+'toSource_toRawOutput':[S+'toSource_toRaw'],
 Rels+'applyReturn_eq':['Drk.FPL.CommutatorSelection.tangentGenerator','Drk.FPL.CommutatorSelection.pairBlock'],
 Rels+'all_rows_iff':[Rows+'all_pair_rows_iff_all_expansions',Rels+'movedRowsSection_eq',Rels+'section_readout_injective'],
 Rels+'outputFields_toRaw_iff':[Rels+'all_rows_iff',Rels+'pointOf_applyReturn'],
 Rels+'relation_toRaw_iff':[Rels+'companion_iff',Rels+'outputFields_toRaw_iff',Rels+'admitted_toRaw_iff'],
 Rels+'relation_iff':[Rels+'relation_toRaw_iff',S+'toRaw_toSource'],
 Rels+'relation_sourceOutput_iff':[Rels+'relation_toRaw_iff',S+'toRaw_toSource'],
 Rels+'uniqueOutput_iff':[Rels+'relation_iff',Rels+'relation_sourceOutput_iff',Rels+'sourceOutput_eq_of_readout'],
 Rels+'sentence_iff':[Rels+'uniqueOutput_iff',S+'admitted_iff'],
 External:[Rels+'sentence_iff','Concise.NativeSpecificationAssembly.exists_unique_of_accepted']}
selected={};specs={}
for n,ds in direct.items():
 assert n in owned and set(ds)<=set(g[n]['body_references']),(n,set(ds)-set(g[n]['body_references']))
 required=set(ds)
 if n==External:required|={'Concise.NativeUniquePairSemantics.check_sound','Concise.NativeFiniteSumSemantics.check_sound','Concise.NativeCompanionMeaning.full_of_accepted','Concise.NativeExpansionMeaning.full_of_accepted'}
 assert required<=closure(n)
 specs[n]={**policy[n],'required':sorted(required),'direct_body':sorted(ds),'diagnostic_only':n in contexts}
 selected[n]={'required_present':sorted(required),'direct_body_required_present':sorted(ds),**owner_results[n]}
helpers=R/'verification/work-native-finite-expansions/checkpoint/evidence/audit';hr=read(helpers/'Helpers-result.json');assert hr['exit_code']==0 and hr['output_sha256']==sha(helpers/'Helpers.log')
# This exact previously printed evidence concerns unchanged original definitions;
# do not describe it as a repeated query in the current95-owner audit.
helper_evidence={'path':str((helpers/'Helpers.log').relative_to(R)),'sha256':sha(helpers/'Helpers.log'),'result_sha256':sha(helpers/'Helpers-result.json'),'scope':'Existing exact prints: pullback map-add/map-smul fields are rfl; Specification._proof_1 is NeZero(1+1); expansion_nonempty is substantive finite-presentation existence, not just a definition.'}
write(D/'all-owned-route-gates.json',policy);write(D/'route-specs.json',specs);write(D/'context-paths.json',paths);write(D/'monitored-supplier-inventory.json',{'historical_theorem_names':sorted(H),'fixed_provider_names':sorted(F),'actually_visible_historical_count':263,'retained_canonical_inventory_count':322,'additional_visible_name':'Drk.DRK.ClosureProposal.mk.congr_simp','not_visible_from_canonical_inventory':sorted({r['name'] for r in read(A/'historical-supplier-inventory.json')}-{r['name'] for r in read(D/'historical-supplier-inventory.json')})})
result={'status':'passed','owned_count':95,'selected_routes':len(selected),'ordinary_selected_routes':sum(n not in contexts for n in selected),'contextual_selected_routes':sum(n in contexts for n in selected),'contextual_owner_count':len(contexts),'full_graph_nodes':len(g),'all_owned_routes':owner_results,'routes':selected,'exact_helper_evidence':helper_evidence,'all_fixed_providers_absent':True,'old_target_laws_absent':['Drk.FPL.ReproductiveSpecificationSymmetry.output_unique','Drk.FPL.ReproductiveSpecificationSymmetry.actual_output_satisfies','Drk.FPL.CarriedAnchorFrame.companion_unique','Drk.FPL.GeneratedSectionPresentations.transported_expansion'],'scope':'Ordinary semantic model/source fidelity and external arbitrary-accepted-clause assembly. Neither decoded numeric joint semantics nor a generic native joint proof checker/member is established here. Scalar/section/function/Lean foundations remain explicit.'}
write(D/'routes.json',result);print(json.dumps({k:v for k,v in result.items() if k not in {'all_owned_routes','routes','exact_helper_evidence'}},indent=2))
