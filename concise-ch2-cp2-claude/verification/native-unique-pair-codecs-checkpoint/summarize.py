from pathlib import Path
import json,hashlib,re,collections
D=Path(__file__).resolve().parent;R=D.parents[2];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
source=D/'NativeUniquePairCodecs.lean';artifact=D/'NativeUniquePairCodecs.olean'
assert re.findall(r'^import\s+(.+)$',source.read_text(),re.M)==['Concise.NativeGeometryCodecs','NativeUniquePairCore']
for label in ['restricted-build','tests','audit']:
 result=read(D/(label+'-result.json'));ip=D/(label+'-inputs.json');inputs=read(ip)
 assert result['exit_code']==0 and result['all_bound_files_unchanged'] and result['all_130_main_sources_unchanged']
 assert result['inputs_sha256']==sha(ip) and '-DwarningAsError=true' in result['command']
 assert result['lean_path']==str(D)+':'+str(D/'imports')
 assert len(inputs['main_source_sha256'])==130
 for group in inputs.values():
  for p,h in group.items():assert sha(R/p)==h,p
assert read(D/'restricted-build-result.json')['artifact_sha256']==sha(artifact)
origins=read(D/'import-origins.json')
for p,row in origins.items():assert sha(D/p)==row['sha256']==sha(R/row['origin']),p
imports={p:re.findall(r'^import\s+(.+)$',(D/p).read_text(),re.M) for p in origins if p.endswith('.lean')}
assert imports=={'imports/Concise/NativeGeometryCore.lean':['Init'],'imports/Concise/NativeGeometryCodecs.lean':['Concise.NativeGeometryCore'],'imports/NativeIdealCore.lean':['Concise.NativeGeometryCore'],'imports/NativeUniquePairCore.lean':['NativeIdealCore']}
a=read(D/'owned-axioms.json');assert a['status']=='passed' and a['owned_count']==len(a['rows'])==82
assert len({r['name'] for r in a['rows']})==82
for row in a['rows']:assert row['module']=='NativeUniquePairCodecs' and row['builtin_axioms']==row['memoized_axioms']==[] and row['equal']
assert a['axiom_union']==[]
graph=read(D/'full-imported-graph.json');g={r['name']:r['references'] for r in graph};assert len(g)==len(graph)==a['full_graph_nodes']
route=read(D/'checkCode-route.json');pending=[route['root']];closure=set()
while pending:
 name=pending.pop()
 if name in closure:continue
 closure.add(name);assert name in g,name;pending.extend(g[name])
assert set(route['closure'])==closure and route['node_count']==len(closure)==644
assert set(route['required'])<=closure and all(not n.startswith(('Concise.NativeCompanion','Concise.NativeQuadrance')) for n in closure)
labels=[s.removeprefix('PASS: ') for s in (D/'tests.log').read_text().splitlines() if s.startswith('PASS: ')]
assert len(labels)==18 and len(set(labels))==18
outputs=['NativeUniquePairCodecs.lean','NativeUniquePairCodecs.olean','restricted-build-result.json','tests-result.json','audit-result.json','owned-axioms.json','full-imported-graph.json','checkCode-route.json','imported-modules.json','Tests.lean','tests.log','summarize.py']
o={'status':'passed','unresolved':[],'source_sha256':sha(source),'artifact_sha256':sha(artifact),'owned_declarations':82,'owned_theorems':sum(r['kind']=='theorem' for r in a['rows']),'axiom_union':[],'full_imported_graph_nodes':len(g),'generic_checkCode_closure_nodes':len(closure),'runtime_checks':labels,'restricted_imports':imports,'all_130_main_sources_unchanged':True,'evidence':{p:sha(D/p) for p in outputs},'proof_scope':['Unconditional exact decode_encode and injectivity for arbitrary Problem and Certificate, all natural indices and list lengths.','Complete arbitrary term grammar; exact length prefixes for lists and nested certificate lists.','Generic nonempty suffix rejection for every encoded payload and bounded suffix.','Both raw codes decoded in full before the actual generic unique-pair checker; accepted codes expose exact decoded syntax and accepted generic check.'],'limits':['Existing scalar semantics and complex field are not imported into this Init-only module and are not derived here.','Runtime tests exercise a small generic unique-pair instance and diverse payloads; this is not a benchmark of the full companion certificate numeral.','No main source, metadata, source mapping or original development has been edited.']}
(D/'validation-summary.json').write_text(json.dumps(o,indent=2)+'\n');print(json.dumps({k:o[k] for k in ['status','owned_declarations','owned_theorems','generic_checkCode_closure_nodes']}));print('summary_sha256',sha(D/'validation-summary.json'))
