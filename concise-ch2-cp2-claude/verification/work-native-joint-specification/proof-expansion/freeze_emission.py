from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];P=D/'emission-checkpoint'
assert not P.exists(),'preserve existing package'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inputs=json.loads((D/'emit-1/inputs.json').read_text());run=json.loads((D/'emit-1/result.json').read_text())
assert run['status']=='passed' and run['exit_code']==0 and run['bound_inputs_unchanged']
assert sha(D/'emit-1/inputs.json')==run['inputs_sha256']
assert all(sha(Path(p))==h for p,h in inputs['files'].items())
assert all(sha(Path(p))==h for p,h in run['output_sha256'].items())
build=json.loads((D/'literal-data-build-1/result.json').read_text())
build_inputs=json.loads((D/'literal-data-build-1/inputs.json').read_text())
assert build['exit_code']==0 and build['bound_inputs_unchanged']
assert build['inputs_sha256']==sha(D/'literal-data-build-1/inputs.json')
assert build['source_sha256']==sha(D/'NativeJointSpecificationLiteral.lean')
assert build['artifact_sha256']==sha(D/'NativeJointSpecificationLiteral.olean')
assert all(sha(Path(p))==h for p,h in build_inputs.items())
review=J/'elaboration/reviews/specification-literal-emitter-source-review.json'
assert review.is_file(),'independent serializer review required'
rev=json.loads(review.read_text());assert rev['status']=='passed' and not rev.get('unresolved',[])
# These inputs are a finite compiler/runtime lineage, not a new global import audit.
origins={}
def copy(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
 assert sha(src)==sha(dst);origins[str(dst.relative_to(P))]=str(src)
all_inputs={**inputs['files'],**build_inputs}
for p,h in all_inputs.items():
 src=Path(p);assert src.is_relative_to(R)
 copy(src,P/'bound-inputs'/src.relative_to(R))
for n in ['Measure.lean','Emit.lean','run_measure.py','run_emit.py','freeze_emission.py','README.md','size.json','emission.json','emission-integrity.json','NativeJointSpecificationLiteral.lean','NativeJointSpecificationLiteral.olean']:
 copy(D/n,P/n)
for n in ['measure-1','measure-2','emit-1','literal-data-build-1']:
 for src in sorted((D/n).rglob('*')):
  if src.is_file():copy(src,P/'attempts'/n/src.relative_to(D/n))
copy(review,P/'reviews'/review.name)
summary={'status':'passed-untrusted-literal-emission','literal_data_strict_compilation':'passed, data only; no acceptance theorem','literal_data_artifact_sha256':sha(D/'NativeJointSpecificationLiteral.olean'),'literal_data_build_result_sha256':sha(D/'literal-data-build-1/result.json'),'kernel_acceptance':'not part of this package; separate root-owned check required','target':'Concise.NativeJointSentence.sentence','literal_source_sha256':sha(D/'NativeJointSpecificationLiteral.lean'),'logical_measurement':json.loads((D/'size.json').read_text()),'payload_measurement':json.loads((D/'emission.json').read_text()),'emitter_sha256':sha(D/'Emit.lean'),'emission_result_sha256':sha(D/'emit-1/result.json'),'independent_review_sha256':sha(review),'main_or_original_writes':False,'scope':'Constructor data only, no equality-to-builder theorem, no mathematical acceptance claim, no native_decide.'}
(P/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file()}
(P/'manifest.json').write_text(json.dumps({'status':'frozen-untrusted-literal-emission','files':files,'source_origins':origins},indent=2)+'\n')
assert all(sha(P/k)==h for k,h in files.items())
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'files':len(files),'manifest_sha256':sha(P/'manifest.json'),'summary_sha256':sha(P/'summary.json')}))
