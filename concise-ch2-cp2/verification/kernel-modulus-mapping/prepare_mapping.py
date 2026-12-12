from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent.parent;M=D/'mapping'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
manifest=read(D/'manifest.json');proposal=read(D/'source-proposal.json')
headers=[]
for x in read(D/'source-inventory.json'):
 s=(D/x['path']).read_text();line=s.splitlines()[x['line']-1]
 assert re.search(r'\b(theorem|def)\s+'+re.escape(x['name'].rsplit('.',1)[-1])+r'(?:\s|:)',line)
 start=sum(len(q) for q in s.splitlines(True)[:x['line']-1]);end=s.index(':=',start)
 headers.append({'declaration':x['name'],'path':x['path'],'kind':x['kind'],'source_header':s[start:end].strip()})
plan={**proposal,'schema_version':1,'expected_main_source_count':102,
 'review_path':'verification/integration-kernel-modulus-source-scope.md','review_sha256':sha(D/'source-scope.md'),
 'independent_review':{'preserved_path':'verification/kernel-modulus-checkpoint/independent-review.json','sha256':sha(D/'independent-review.json')},
 'canonical_audit_evidence':{'preserved_path':'verification/integration-kernel-modulus.json','sha256':sha(D/'manifest.json'),'status':manifest['status']},
 'expected_signature_headers':headers,'owned_contract':read(D/'owned-contract.json'),'required_main_routes':read(D/'main-route-config.json'),
 'mapping_scope':'Two exact non-log displayed clauses only; separately appended ordinary finite-log domain clarification. Original whole status and all prior semantics remain unchanged.'}
p=M/'mapping-plan.json';p.write_text(json.dumps(plan,indent=2,ensure_ascii=False)+'\n');print('plan',sha(p))
