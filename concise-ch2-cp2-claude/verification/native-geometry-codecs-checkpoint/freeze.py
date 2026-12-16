from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
D=Path(__file__).resolve().parent;R=D.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
assert R.name=='concise-ch2-cp2'
assert not (D/'manifest.json').exists()
audit=read(D/'owned-axioms.json');run=read(D/'Audit-result.json');v=read(D/'verification-result.json')
assert audit['status']=='passed' and audit['owned_count']==len(audit['rows'])==113 and audit['axiom_union']==[]
assert all(r['builtin_axioms']==r['memoized_axioms']==[] and r['equal'] for r in audit['rows'])
assert run['exit_code']==0 and run['all_bound_files_unchanged']
assert run['inputs_sha256']==sha(D/'audit-inputs.json')
for p,h in read(D/'audit-inputs.json').items():assert sha(D/p)==h,p
for p,h in read(D/'verification-inputs.json').items():assert sha(D.parent/p)==h,p
assert v['status']=='passed' and v['raw_tests']==14 and all(r['exit_code']==0 and r['bound_inputs_unchanged'] for r in v['results'])
assert v['source_sha256']==sha(D/'NativeGeometryCodecs.lean') and v['artifact_sha256']==sha(D/'NativeGeometryCodecs.olean')
review=read(D/'independent-review.json')
assert review['status'].startswith('passed') and review['unresolved']==[]
# The review's exact format is finalized by its independent author, but it must bind the current source.
assert sha(D/'NativeGeometryCodecs.lean') in json.dumps(review)
assert sha(D/'audit.py') in json.dumps(review)
assert sha(D/'owned-axioms.json') in json.dumps(review)
B=R/'verification/native-geometry-baseline';base=read(B/'manifest.json')
assert sha(B/'manifest.json')=='fa5b999bbed09ff81bc3f214a850a5b2581cfd8e8a7ac3440434abcc1a74f0f2'
assert all(sha(R/p)==h for p,h in base['source_sha256'].items())
core=D.parent/'core/manifest.json'
assert sha(core)=='a7a40b444f081aaadbdb0346787abfa75ef3642d0d9f730b45eaceb90034b601'
selected=['NativeGeometryCodecs.lean','NativeGeometryCodecs.olean','CodecTests.lean','verify.py','verification-inputs.json','verification-result.json','strict-compile-result.json','strict-compile.log','raw-code-tests-result.json','raw-code-tests.log','audit.py','audit-head.txt','audit-tail.txt','Audit.lean','audit-inputs.json','Audit-result.json','Audit.log','owned-axioms.json','full-imported-graph.json','imported-modules.json','independent-review.json','freeze.py']
selected += [str(p.relative_to(D)) for p in sorted((D/'initial-working').rglob('*')) if p.is_file()]
selected += [str(p.relative_to(D)) for p in sorted((D/'audit-attempt-1').rglob('*')) if p.is_file()]
files={p:sha(D/p) for p in selected}
manifest={'status':'frozen-private-native-geometry-codecs','time_utc':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(D/'NativeGeometryCodecs.lean'),'artifact_sha256':sha(D/'NativeGeometryCodecs.olean'),'namespace':'Concise.NativeGeometryCodecs','module':'NativeGeometryCodecs','source_imports':['NativeGeometryCore'],'core_manifest':{'path':str(core.relative_to(R)),'sha256':sha(core)},'baseline_manifest':{'path':str((B/'manifest.json').relative_to(R)),'sha256':sha(B/'manifest.json')},'owned_declarations':113,'owned_theorems':57,'owned_definitions':56,'axiom_union':[],'builtin_memo_equal':True,'strict_compile':True,'raw_code_execution_checks':14,'independent_review_sha256':sha(D/'independent-review.json'),'files':files,'file_count':len(files),'scope':'Complete native scalar Term/Formula/Proof syntax encoded as numerals with unconditional structural decode/encode roundtrips and injective encoders. Raw checkCode decodes both inputs before the generic guarded rational/star checker. Every codec-owned declaration, including generated declarations, has empty builtin and memoized axiom dependencies. Initial nonempty-axiom working draft and failed initial audit remain historical only. Scalar semantics, actual packet membership, geometry meaning, canonical integration and their audits are separate. No main source or metadata changed.','main119_sources_unchanged':True,'main_files_written':False,'original_files_written':False,'goal_status':'active'}
p=D/'manifest.json';p.write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest':str(p.relative_to(R)),'sha256':sha(p),'files':len(files)}))
