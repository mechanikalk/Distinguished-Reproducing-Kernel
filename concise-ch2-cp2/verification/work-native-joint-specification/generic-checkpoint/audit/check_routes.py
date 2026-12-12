"""Measured full-closure policy for generic11, with exact logical/metatheory scope."""
from pathlib import Path
from collections import Counter,defaultdict,deque
import hashlib,json
D=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert read(D/'result.json')['status']=='passed' and read(D/'result.json')['exit_code']==0
ax=read(D/'owned-axioms.json');rows={r['name']:r for r in read(D/'full-graph.json')};owned={r['name']:r for r in ax['rows']};mods=set(read(D/'preparation.json')['modules'])
assert len(owned)==ax['owned_count']==1174 and len(rows)==2055 and len(mods)==11
assert set(owned)==set(read(D/'compiled-inventory.json'))
assert not any(r['kind']=='missing' for r in rows.values())
assert all(n in rows for r in rows.values() for n in r['dependencies'])
assert all(n in rows for r in rows.values() for n in r['type_references']+r['body_references'])
collector_terminal_type_edges={n:sorted((set(r['type_references'])|set(r['body_references']))-set(r['dependencies'])) for n,r in rows.items() if (set(r['type_references'])|set(r['body_references']))-set(r['dependencies'])}
assert collector_terminal_type_edges=={'Quot.mk':['Quot'],'Quot.lift':['Eq','Quot']}
def edges(n):return set(rows[n]['dependencies'])|set(rows[n]['type_references'])|set(rows[n]['body_references'])
assert not any(r['module'].startswith(('Mathlib','Drk')) for r in rows.values())
assert read(D/'result.json')['mathlib_or_drk_modules']==[]
cache={}
def closure(n):
 if n not in cache:
  out=set();todo=[n]
  while todo:
   k=todo.pop()
   if k in out:continue
   out.add(k);todo+=list(edges(k))
  cache[n]=out
 return cache[n]
axes={n for n,r in rows.items() if r['kind']=='axiom'};assert axes=={'propext','Quot.sound'}
allg={}
for n,r in owned.items():
 c=closure(n);expected=sorted(axes&c);assert sorted(r['builtin_axioms'])==sorted(r['memoized_axioms'])==expected and r['equal']
 assert r['module'] in mods and rows[n]['module']==r['module'] and rows[n]['kind']==r['kind']
 assert not any(rows[k]['module'].startswith(('Mathlib','Drk')) for k in c)
 assert 'sorryAx' not in c and 'Classical.choice' not in c
 if r['module']!='NativeJointBooleanCountermodel':assert not any(rows[k]['module'] in ['NativeJointSentence','NativeJointBooleanCountermodel'] for k in c),n
 allg[n]={'module':r['module'],'kind':r['kind'],'axioms':expected,'full_dependency_count':len(c),'forbidden_modules':['Mathlib','Drk'],'target_sentence_independent':r['module']!='NativeJointBooleanCountermodel','fixed_geometric_supplier_absent':True}
N='Concise.NativeJoint';specs={}
def add(root,required=(),direct=(),empty=False,group='generic'):
 specs[N+root]={'required':[N+x for x in required],'direct_body':[N+x for x in direct],'empty_axioms_required':empty,'group':group}
add('Elaboration.infer_iff_elaborates',['Elaboration.elaborate','Syntax.infer'])
add('Elaboration.wellFormed_iff_elaborates',['Elaboration.elaborateFormula','Syntax.wellFormed'])
add('TypedMeaning.rawHolds_iff_interpret',['TypedMeaning.RawHolds','TypedMeaning.interpretFormula'])
add('Substitution.renameTerm_sound',['Substitution.renameTerm','TypedMeaning.evalTerm'])
add('Substitution.substTerm_sound',['Substitution.substTerm','TypedMeaning.evalTerm'])
add('Substitution.substFormula_sound',['Substitution.substFormula','TypedMeaning.evalFormula'])
add('Derivation.sound',['Substitution.substTerm_sound','Substitution.substFormula_sound','TypedMeaning.evalFormula'])
add('Derivation.closed_sound',['Derivation.sound'],['Derivation.sound'])
add('ProofChecker.checkTyped',['ProofChecker.castProof','ProofChecker.lookupHyp','Elaboration.elaborateFormula','Substitution.substFormula'],empty=True)
add('ProofChecker.check',['ProofChecker.checkTyped','Elaboration.elaborateFormula'],['ProofChecker.checkTyped','Elaboration.elaborateFormula'],True)
add('ProofChecker.check_sound',['ProofChecker.check','Derivation.closed_sound'],['Derivation.closed_sound'])
add('ProofCodecs.decodeProof_encode',['ProofCodecs.decodeProof','ProofCodecs.encodeProof'],empty=True)
add('ProofCodecs.encodeProof_injective',['ProofCodecs.encodeProof'],empty=True)
add('ProofCodecs.rawCheck',['ProofCodecs.decodeProof','Codecs.decodeFormula','ProofChecker.check'],['ProofCodecs.decodeProof','Codecs.decodeFormula','ProofChecker.check'],True)
add('ProofCodecs.rawCheck_encode',['ProofCodecs.rawCheck','ProofCodecs.decodeProof_encode'],empty=True)
add('ProofCodecs.rawCheck_sound',['ProofChecker.check_sound','ProofCodecs.rawCheck'],['ProofChecker.check_sound'])
for suffix in ['accepts_beta_under_binder','accepts_fresh_universal','accepts_function_extensionality','accepts_reflexivity','accepts_witness','rejects_captured_beta','rejects_captured_hypothesis','rejects_escaping_existential','rejects_out_of_scope_witness','rejects_unavailable_hypothesis','rejects_unequal_reflexivity']:
 add('ProofChecks.'+suffix,['ProofChecker.check'],empty=True,group='computed-positive-or-negative')
add('ProofChecks.no_closed_index_witness',['ProofChecker.check_sound'],group='empty-index-logical-boundary')
add('BooleanCountermodel.sentence_elaborates',['Sentence.sentence','Elaboration.elaborateFormula'],empty=True,group='lawless-model')
add('BooleanCountermodel.sentence_typed_false',['BooleanCountermodel.no_companion','BooleanCountermodel.source','BooleanCountermodel.sentenceTyped','Sentence.sentence'],group='lawless-model')
add('BooleanCountermodel.raw_sentence_false',['BooleanCountermodel.sentence_typed_false','BooleanCountermodel.sentence_elaborates'],['BooleanCountermodel.sentence_typed_false','BooleanCountermodel.sentence_elaborates'],group='lawless-model')
add('BooleanCountermodel.no_checked_sentence',['BooleanCountermodel.raw_sentence_false','ProofChecker.check_sound'],['BooleanCountermodel.raw_sentence_false','ProofChecker.check_sound'],group='lawless-model')
routes={}
assert all(({n}|set(s['required'])|set(s['direct_body']))<=rows.keys() for n,s in specs.items())
for n,s in specs.items():
 assert n in owned,n;c=closure(n)
 assert set(s['required'])<=c,(n,set(s['required'])-c)
 assert set(s['direct_body'])<=set(rows[n]['body_references']),(n,set(s['direct_body'])-set(rows[n]['body_references']))
 if s['empty_axioms_required']:assert not owned[n]['builtin_axioms'],n
 routes[n]={**s,'module':owned[n]['module'],'kind':owned[n]['kind'],'axioms':owned[n]['builtin_axioms'],'full_dependency_count':len(c),'required_present':s['required'],'direct_body_present':s['direct_body']}
def path(start,target):
 queue=deque([start]);seen={start:None}
 while queue:
  k=queue.popleft()
  if k==target:
   chain=[]
   while seen[k] is not None:
    parent=seen[k];r=rows[parent];kind='TYPE' if k in r['type_references'] else 'BODY' if k in r['body_references'] else 'INDUCTIVE_CONSTRUCTOR';chain.append({'from':parent,'to':k,'edge':kind});k=parent
   return list(reversed(chain))
  for dep in sorted(edges(k)):
   if dep not in seen:seen[dep]=k;queue.append(dep)
 raise AssertionError((start,target))
paths={n:{a:path(n,a) for a in owned[n]['builtin_axioms']} for n in specs if owned[n]['builtin_axioms']}
by=defaultdict(list)
for r in owned.values():by[r['module']].append(r)
summary={'status':'passed','owned_count':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned.values()),'modules':len(mods),'full_graph_nodes':len(rows),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in owned.values())),'module_counts':{m:{'owners':len(rs),'theorems':sum(r['kind']=='theorem' for r in rs),'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rs))} for m,rs in sorted(by.items())},'all_owned_routes':len(allg),'selected_routes':len(routes),'selected_groups':dict(Counter(r['group'] for r in routes.values())),'no_mathlib_or_drk_imports_or_closure':True,'classical_choice_absent':True,'semantic_axioms_retained':['propext','Quot.sound'],'computational_endpoints_empty_axioms':['Concise.NativeJointProofChecker.checkTyped','Concise.NativeJointProofChecker.check','Concise.NativeJointProofCodecs.rawCheck','Concise.NativeJointProofCodecs.decodeProof_encode'],'scope':'Actual generic typed elaboration, total semantics for arbitrary ScalarOps/possibly empty Index, natural deduction and exact numeric proof checking. The Boolean countermodel refutes the full actual joint AST for this lawless scalar model, therefore no proof in the present purely logical checker is accepted for that sentence. It does not refute the complex datum and does not claim algebraic laws, list induction, geometric target proof or stored membership. Scalar/section foundations are not derived.','raw_expression_scope':'Only structural hashes/universe names exported; no raw expression preservation or body equality claim.','builtin_quotient_terminal_type_edges':collector_terminal_type_edges,'full_route_edge_policy':'Union of actual TYPE/BODY references and collector inductive-constructor edges; builtin quotient type edges included explicitly.'}
for name,data in [('all-owned-route-gates.json',allg),('route-specs.json',specs),('routes.json',routes),('axiom-paths.json',paths),('summary.json',summary)]:
 p=D/name;assert not p.exists();p.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(summary,indent=2))
