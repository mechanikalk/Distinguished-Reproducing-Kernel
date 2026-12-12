from pathlib import Path
from collections import Counter
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'extended-codecs/audit';O=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(D/'result.json');i=read(D/'inputs.json');assert r['status']=='passed' and r['exit_code']==0 and r['inputs_sha256']==sha(D/'inputs.json') and r['command']==i['command'] and '-DwarningAsError=true' in r['command'];assert all(r[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound']);assert r['mathlib_or_drk_modules']==[]
for p,h in i['files'].items():assert sha(Path(p))==h,p
for row in read(D/'preparation.json')['source_origins'].values():assert sha(Path(row['path']))==row['sha256']
z=read(D/'resolved-import-artifacts.json');assert not z['missing'] and len(z['rows'])==2065
for x in z['rows']:assert sha(Path(x['artifact']))==x['sha256']==i['files'][x['artifact']]
g={x['name']:x for x in read(D/'full-graph.json')};owned=read(D/'owned-axioms.json')['rows'];names={x['name'] for x in owned};assert len(g)==1081 and len(names)==len(owned)==61 and names==set(read(D/'compiled-inventory.json'));gates=read(D/'all-owned-route-gates.json');specs=read(D/'route-specs.json');routes=read(D/'routes.json');assert names==set(gates) and set(specs)==set(routes) and len(specs)==24
ban={'NativeJointSentence','NativeJointBooleanCountermodel','NativeJointScalarReflectionCore','NativeJointScalarReflectionSemantics','NativeJointCombinedCore','NativeJointComplexRules','NativeJointCompanionCertificate','NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate','NativeJointSpecificationCertificate'};cl={}
for x in owned:
 n=x['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(set(g[k]['dependencies'])|set(g[k]['type_references'])|set(g[k]['body_references']))
 cl[n]=seen;ax={k for k in seen if g[k]['kind']=='axiom'};assert ax==set(x['builtin_axioms'])==set(x['memoized_axioms']) and x['equal'];assert ax<={'propext','Quot.sound'};assert not any(g[k]['module'].startswith(('Mathlib','Drk')) or g[k]['module'] in ban for k in seen);assert gates[n]['full_dependency_count']==len(seen) and set(gates[n]['axioms'])==ax
for n,p in specs.items():
 assert set(p['required'])<=cl[n] and set(p.get('direct_body',[]))<=set(g[n]['body_references']);assert routes[n]['full_dependency_count']==len(cl[n]);assert not p.get('empty_axioms_required') or not gates[n]['axioms']
 if n.startswith('Concise.NativeJointExtendedCodecs.'):assert not any(g[k]['module']=='NativeJointExtendedCodecChecks' for k in cl[n])
assert Counter(','.join(sorted(x['builtin_axioms']))or'none' for x in owned)=={'none':59,'propext':1,'Quot.sound,propext':1}
files=['Audit.lean','run.py','check_routes.py','inputs.json','result.json','owned-axioms.json','full-graph.json','all-owned-route-gates.json','route-specs.json','routes.json','summary.json','resolved-import-artifacts.json']
out={'status':'passed-independent-auditor-policy-review','unresolved':[],'review_helper_sha256':sha(Path(__file__)),'source_review_sha256':sha(O/'extended-codec-source-review.json'),'reviewed_sha256':{str((D/p).relative_to(R)):sha(D/p) for p in files},'owned_count':61,'all_owned_routes':61,'selected_routes':24,'kernel_tests':15,'imported_modules':2065,'axiom_distribution':{'empty':59,'propext':1,'propext_Quot':1},'no_Mathlib_Drk_target_provider':True,'scope':'Independent collector/runner and lineage inspection plus full exported TYPE/BODY/dependency replay. No duplicate Lean audit. Exact generic22-tag numeral serialization and decoder/check boundary only; concrete RuleCodec instances and whole joint numeric membership remain separate. No blanket empty-axiom claim for semantic and decoding-evidence theorems.'}
p=O/'extended-codec-audit-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
