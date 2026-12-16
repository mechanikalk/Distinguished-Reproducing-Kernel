from pathlib import Path
from collections import Counter
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'elaboration/sentence-audit';O=R/'verification/work-native-expansion-integration/mapping/next-joint-logic-review';A=R/'verification/native-finite-expansion-canonical-checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(D/'result.json');i=read(D/'inputs.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_imported_primary_artifacts_bound'];assert r['inputs_sha256']==sha(D/'inputs.json') and r['command']==i['command'] and '-DwarningAsError=true' in r['command']
for p,h in i['files'].items():assert sha(Path(p))==h,p
z=read(D/'resolved-import-artifacts.json');assert not z['missing'] and len(z['rows'])==5553
for x in z['rows']:assert sha(Path(x['artifact']))==x['sha256']==i['files'][x['artifact']]
g={x['name']:x for x in read(D/'full-graph.json')};owned=read(D/'owned-axioms.json')['rows'];names={x['name'] for x in owned};assert len(g)==17312 and len(names)==len(owned)==98 and names==set(read(D/'compiled-inventory.json'))
H={x['name'] for x in read(A/'historical-supplier-inventory.json')}|{x['name'] for x in read(D/'historical-supplier-inventory.json')};F=set(read(A/'fixed-supplier-inventory.json'));assert len(H)==323 and len(F)==27
M='Concise.NativeJointSentenceMeaning.';num='Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1';contexts={M+n:{num} for n in ['sentenceMeaning_iff_source','rawHolds_sentence_iff_source']};core={'NativeJointSentenceStaged','NativeJointGenericSentence'};policy=read(D/'all-owned-route-gates.json');rep=read(D/'routes.json');specs=read(D/'route-specs.json');assert set(policy)==names==set(rep['all_owned_routes']);cl={}
for x in owned:
 n=x['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(g[k]['dependencies'])
 cl[n]=seen;ax={k for k in seen if g[k]['kind']=='axiom'};assert ax==set(x['builtin_axioms'])==set(x['memoized_axioms']) and x['equal'];assert ax<={'propext','Quot.sound','Classical.choice'}
 expected=contexts.get(n,set());assert seen&H==expected and not seen&F
 p=policy[n];q=rep['all_owned_routes'][n];assert set(p['forbidden'])==H|F and set(p['diagnostic_expected_present'])==expected and p['fixed_certificate_independence'];assert q['full_dependency_count']==len(seen) and set(q['forbidden_absent'])==(H|F)-expected
 if x['module'] in core:assert not ax and not any(g[k]['module'].startswith(('Mathlib','Drk','NativeJointSourceModel','NativeJointRelationModel','NativeJointSentenceMeaning')) for k in seen)
 full=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in full:full.add(k);todo.extend(set(g[k]['dependencies'])|set(g[k]['type_references'])|set(g[k]['body_references']))
 assert full&H==expected and not full&F and {k for k in full if g[k]['kind']=='axiom'}==ax
for n,p in specs.items():assert set(p['required'])<=cl[n] and set(p['direct_body'])<=set(g[n]['body_references']) and p['diagnostic_only']==(n in contexts)
assert len(specs)==24 and rep['ordinary_selected_routes']==22 and len(contexts)==2;assert sum(x['module'] in core for x in owned)==20;assert Counter(','.join(sorted(x['builtin_axioms']))or'none' for x in owned)=={'none':26,'Classical.choice,Quot.sound,propext':72}
assert len(set(read(D/'source-theorem-headers.json')))==36
fs=['Audit.lean','run.py','check_routes.py','inputs.json','result.json','full-graph.json','owned-axioms.json','routes.json','all-owned-route-gates.json','route-specs.json','context-paths.json','source-theorem-headers.json']
out={'status':'passed-independent-auditor-policy-review','unresolved':[],'review_helper_sha256':sha(Path(__file__)),'reviewed_sha256':{str((D/n).relative_to(R)):sha(D/n) for n in fs},'source_scope_review_sha256':sha(O/'sentence-source-scope-review.json'),'bound_files_rehashed':len(i['files']),'imported_artifacts':5553,'owned_count':98,'generic20_all_empty_axioms':True,'all_owned_routes':98,'selected_routes':24,'ordinary_routes':22,'numeric_context_routes':2,'exact_contexts':{k:sorted(v) for k,v in contexts.items()},'axiom_distribution':{'empty':26,'standard3':72},'all27_fixed_absent':True,'scope':'Static collector/runner/policy inspection and independent Python closure replay, including exported TYPE/BODY union. No duplicate Lean run. Full-description equivalence only; complex model and exactly two Specification numeric-helper contexts remain. No accepted whole-joint certificate/membership or foundational closure claim.'}
p=O/'sentence-audit-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
