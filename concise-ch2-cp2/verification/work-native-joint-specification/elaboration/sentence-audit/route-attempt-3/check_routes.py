from pathlib import Path
from collections import Counter,deque
import json,hashlib,re
D=Path(__file__).resolve().parent;E=D.parent;J=E.parent;R=J.parents[1];A=R/'verification/native-finite-expansion-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
r=read(D/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_imported_primary_artifacts_bound'];assert r['inputs_sha256']==sha(D/'inputs.json')
co=read(E/'sentence-source-cohort.json')
for row in co['modules']:
 assert sha(Path(row['source']))==row['source_sha256'];assert sha(Path(row['artifact']))==row['artifact_sha256']
grows=read(D/'full-graph.json');g={v['name']:v for v in grows};assert len(g)==len(grows)==17312 and all(d in g for v in grows for d in v['dependencies'])
a=read(D/'owned-axioms.json');owned={v['name']:v for v in a['rows']};assert a['status']=='passed' and len(owned)==a['owned_count']==98
H={v['name'] for v in read(A/'historical-supplier-inventory.json')}|{v['name'] for v in read(D/'historical-supplier-inventory.json')};F=set(read(A/'fixed-supplier-inventory.json'));assert len(H)==323 and len(F)==27
M='Concise.NativeJointSentenceMeaning.';G='Concise.NativeJointGenericSentence.';S='Concise.NativeJointSentenceStaged.';RM='Concise.NativeJointRelationModel.';SM='Concise.NativeJointSourceModel.';TM='Concise.NativeJointTypedMeaning.';EL='Concise.NativeJointElaboration.'
Spec='Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1';contexts={M+n:{Spec} for n in ['sentenceMeaning_iff_source','rawHolds_sentence_iff_source']};cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   q=todo.pop()
   if q not in seen:seen.add(q);todo+=g[q]['dependencies']
  cache[n]=seen
 return cache[n]
def path(root,target):
 prev={root:None};todo=deque([root])
 while todo and target not in prev:
  n=todo.popleft()
  for lab,key in [('TYPE','type_references'),('BODY','body_references'),('DECLARATION','dependencies')]:
   for q in g[n][key]:
    if q not in prev:prev[q]=(n,lab);todo.append(q)
 assert target in prev;out=[];q=target
 while prev[q] is not None:
  p,lab=prev[q];out.append({'from':p,'edge':lab,'to':q});q=p
 return list(reversed(out))
core_modules={'NativeJointSentenceStaged','NativeJointGenericSentence'};policy={};results={};paths={}
for n,row in owned.items():
 reached=closure(n);expected=contexts.get(n,set());assert reached&H==expected,(n,sorted(reached&H));assert not reached&F,n
 assert row['equal'] and row['builtin_axioms']==row['memoized_axioms'];assert set(row['builtin_axioms'])<={'propext','Quot.sound','Classical.choice'}
 if row['module'] in core_modules:
  assert not row['builtin_axioms'];assert not any(g[q]['module'].startswith(('Mathlib.','Drk.','NativeJointSourceModel','NativeJointRelationModel','NativeJointSentenceMeaning')) for q in reached),(n,'unexpected concrete-model closure')
 policy[n]={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms']),'forbidden':sorted(H|F),'diagnostic_expected_present':sorted(expected),'diagnostic_kind':'source-Specification-numeric-index' if expected else 'none','fixed_certificate_independence':True,'fixed_suppliers_expected_present':[]}
 results[n]={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms']),'full_dependency_count':len(reached),'forbidden_absent':sorted((H|F)-expected),'diagnostic_suppliers_reached':sorted(expected),'fixed_suppliers_reached':[]}
 if expected:paths[n]={q:path(n,q) for q in expected}
required={
 S+'erases':[EL+'eraseFormula','Concise.NativeJointSentence.sentence'],
 S+'elaborates':[EL+'elaborateFormula','Concise.NativeJointSentence.sentence'],
 G+'eval_sentence_iff':[TM+'evalFormula',S+'sentence',G+'Sentence'],
 M+'generatedMeaning_literal':[M+'generatedMeaning',TM+'interpretFormula',M+'GeneratedFormula'],
 M+'pointEquiv_return':[M+'literalReturn',RM+'applyReturn'],
 M+'literalKernel_down':[M+'literalKernel','Drk.FPL.KernelJetCarrier.kernel'],
 M+'sectionEquiv_rows':[M+'literalRows',RM+'rowsSection',M+'literalKernel_down'],
 M+'sectionEquiv_movedRows':[M+'literalMovedRows',RM+'movedRowsSection',M+'pointEquiv_return'],
 M+'literalGenerated_iff':[M+'sectionEquiv_rows',SM+'Generated'],
 M+'literalAdmitted_iff':[M+'kernelEquiv_literal',SM+'Admitted'],
 M+'literalCompanion_iff':[M+'LiteralCompanion',RM+'Companion'],
 M+'literalOutputFields_iff':[M+'sectionEquiv_rows',M+'sectionEquiv_movedRows',M+'kernelEquiv_return',RM+'OutputFields'],
 M+'literalRelation_iff':[M+'literalGenerated_iff',M+'literalAdmitted_iff',M+'literalCompanion_iff',M+'literalOutputFields_iff'],
 M+'literalSentence_iff':[M+'literalRelation_iff',M+'literalGenerated_iff',M+'literalAdmitted_iff',RM+'Sentence'],
 M+'generic_kernel':[G+'kernel',M+'literalKernel'],
 M+'generic_rows':[G+'rowsSection',M+'literalRows',M+'generic_kernel'],
 M+'generic_movedRows':[G+'movedRowsSection',M+'literalMovedRows',M+'generic_kernel',G+'applyReturn',M+'literalReturn'],
 M+'generic_companion':[G+'Companion',M+'LiteralCompanion'],
 M+'generic_fields':[G+'applyReturn',M+'literalReturn',M+'generic_rows',M+'generic_movedRows',G+'Fields'],
 M+'generic_relation':[M+'generic_generated',M+'generic_admitted',M+'generic_companion',M+'generic_fields'],
 M+'generic_sentence':[M+'generic_generated',M+'generic_admitted',M+'generic_relation',G+'Sentence'],
 M+'sentenceMeaning_literal':[G+'eval_sentence_iff',M+'generic_sentence',S+'elaborates',TM+'interpretFormula'],
 M+'sentenceMeaning_iff_source':[M+'sentenceMeaning_literal',M+'literalSentence_iff',RM+'sentence_iff'],
 M+'rawHolds_sentence_iff_source':[TM+'rawHolds_iff_interpret',M+'sentenceMeaning_iff_source']}
direct={
 M+'sentenceMeaning_literal':[G+'eval_sentence_iff',M+'generic_sentence',S+'elaborates'],
 M+'literalRelation_iff':[M+'literalGenerated_iff',M+'literalAdmitted_iff',M+'literalCompanion_iff',M+'literalOutputFields_iff'],
 M+'literalSentence_iff':[M+'literalRelation_iff',M+'literalGenerated_iff',M+'literalAdmitted_iff'],
 M+'sentenceMeaning_iff_source':[M+'sentenceMeaning_literal',M+'literalSentence_iff',RM+'sentence_iff'],
 M+'rawHolds_sentence_iff_source':[TM+'rawHolds_iff_interpret',M+'sentenceMeaning_iff_source']}
specs={};selected={}
for n,req in required.items():
 assert n in owned;req=set(req);dr=set(direct.get(n,[]));assert req<=closure(n),(n,req-closure(n));assert dr<=set(g[n]['body_references']),(n,dr-set(g[n]['body_references']))
 specs[n]={**policy[n],'required':sorted(req),'direct_body':sorted(dr),'diagnostic_only':n in contexts};selected[n]={**results[n],'required_present':sorted(req),'direct_body_required_present':sorted(dr)}
headers=[]
for row in co['modules']:
 src=Path(row['source']).read_text();ns=re.search(r'^namespace (\S+)',src,re.M).group(1)
 for name in re.findall(r'^[ \t]*(?:@\[[^\n]*\]\s*)?theorem\s+([A-Za-z_][A-Za-z_0-9]*)',src,re.M):
  n=ns+'.'+name;assert n in owned and owned[n]['module']==row['module'] and owned[n]['kind']=='theorem',n;headers.append(n)
assert len(headers)==39 and len(set(headers))==39
write(D/'all-owned-route-gates.json',policy);write(D/'route-specs.json',specs);write(D/'context-paths.json',paths);write(D/'source-theorem-headers.json',headers)
summary={'status':'passed','cohort_sha256':sha(E/'sentence-source-cohort.json'),'audit_result_sha256':sha(D/'result.json'),'audit_inputs_sha256':sha(D/'inputs.json'),'full_graph_sha256':sha(D/'full-graph.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'owned_count':98,'owned_theorem_count':sum(v['kind']=='theorem' for v in owned.values()),'source_named_theorem_headers':len(headers),'core_owned_count':sum(v['module'] in core_modules for v in owned.values()),'core_owned_theorem_count':sum(v['module'] in core_modules and v['kind']=='theorem' for v in owned.values()),'axiom_distribution':dict(Counter(','.join(sorted(v['builtin_axioms'])) or 'none' for v in owned.values())),'full_graph_nodes':len(g),'all_owned_routes':results,'routes':selected,'selected_routes':len(selected),'ordinary_selected_routes':len(selected)-len(contexts),'contextual_selected_routes':len(contexts),'contextual_owner_count':len(contexts),'all_fixed_providers_absent':True,'monitored_historical_suppliers':len(H),'monitored_fixed_suppliers':len(F),'scope':'Exact whole literal raw AST interpretation ↔ original Specification for both faces and arbitrary/empty Index. Pure generic20 owners have AX[] and no Mathlib/Drk proof closure. Complex/source semantics retain standard3 and exactly the original Specification numeric index helper on the two final equivalences. No native joint proof acceptance/membership or foundational closure is claimed.'}
write(D/'routes.json',summary);print(json.dumps({k:v for k,v in summary.items() if k not in {'all_owned_routes','routes'}},indent=2))
