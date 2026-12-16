from pathlib import Path
import json,hashlib,collections
D=Path(__file__).resolve().parent;R=D.parents[2];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'audit-inputs.json') and run['bound_source_artifact_files_unchanged']
for p,h in read(D/'audit-inputs.json')['files'].items():assert sha(R/p)==h,p
ax=read(D/'owned-axioms.json');assert ax['owned_count']==44
assert all(r['builtin_axioms']==r['memoized_axioms']==[] and r['equal'] and r['module']=='NativeEqualityCodecs' for r in ax['rows'])
graph={r['name']:r for r in read(D/'full-graph.json')};assert len(graph)==764 and all(r['kind']!='missing' for r in graph.values())
forbidden_prefixes=['Drk.','Mathlib.','Concise.NativeKernelReturn','Concise.NativeFrameKernel','Concise.NativeEqualitySemantics.','Concise.NativeEqualityProblemSemantics.','Concise.NativeUniquePairSemantics.','Concise.NativeCompanion']
cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   r=todo.pop()
   if r in seen:continue
   seen.add(r);todo.extend(graph[r]['dependencies'])
  cache[n]=seen
 return cache[n]
all_rows=[]
for r in ax['rows']:
 reached=closure(r['name']);assert not {'sorryAx','propext','Classical.choice','Quot.sound'}&reached
 assert not [n for n in reached if any(n.startswith(p) or graph[n]['module'].startswith(p) for p in forbidden_prefixes)]
 all_rows.append({'name':r['name'],'passed':True,'closure_count':len(reached)})
C='Concise.NativeEqualityCodecs.';T='Concise.NativeUniquePairCodecs.Tokens.'
required={C+'proof_wire_roundtrip':[C+'terms_wire_roundtrip','Concise.NativeEqualityCore.Proof.rec'],C+'proofPayloadCodec':[C+'proofToWire',C+'proofFromWire',C+'proof_wire_roundtrip'],C+'problemCodec':[C+'problemWireCodec',C+'problemToWire',C+'problemFromWire',C+'problem_wire_roundtrip'],C+'decodeProof_encode':[T+'decode_encode',C+'proofCodec'],C+'decodeProblem_encode':[T+'decode_encode',C+'problemCodec'],C+'encodeProof_injective':[T+'encode_injective',C+'proofCodec'],C+'encodeProblem_injective':[T+'encode_injective',C+'problemCodec'],C+'checkCode':[C+'decodeProof',C+'decodeProblem','Concise.NativeEqualityProblemCore.check'],C+'checkCode_encoded':[C+'decodeProof_encode',C+'decodeProblem_encode'],C+'checkCode_decoded':[C+'checkCode',C+'decodeProof',C+'decodeProblem'],C+'checkCode_problem':[C+'checkCode_decoded',C+'decodeProblem_encode']}
rows=[]
for root,req in required.items():
 assert set(req)<=closure(root),(root,set(req)-closure(root))
 direct=[r for r in req if not (root==C+'proofPayloadCodec' and r==C+'proof_wire_roundtrip')]
 if root==C+'proofPayloadCodec':
  direct += [C+'proofPayloadCodec._proof_2']
  assert C+'proof_wire_roundtrip' in closure(C+'proofPayloadCodec._proof_2')
 assert set(direct)<=set(graph[root]['body_references']),(root,set(direct)-set(graph[root]['body_references']))
 rows.append({'root':root,'required':req,'direct_body':direct,'passed':True,'closure_count':len(closure(root))})
result={'status':'passed','owned_count':44,'owned_theorems':sum(r['kind']=='theorem' for r in ax['rows']),'axiom_union':[],'fresh_builtin_memo_queries':44,'all_owned_direction_checks':all_rows,'routes':rows,'forbidden_prefixes':forbidden_prefixes,'full_imported_graph_nodes':len(graph),'source_sha256':sha(D/'NativeEqualityCodecs.lean'),'artifact_sha256':sha(D/'NativeEqualityCodecs.olean'),'scope':'Generic exact recursive Proof and complete Problem numeral codecs. All44 actual owners freshly AX[], with full TYPE/BODY/constructor closure independent of semantic, geometric and fixed kernel-return providers. Corrected EqualityCore premise lookup is the only dependency correction; codec source and artifact are unchanged.'}
(D/'routes.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':'passed','owners':44,'routes':len(rows),'report_sha256':sha(D/'routes.json')}))
