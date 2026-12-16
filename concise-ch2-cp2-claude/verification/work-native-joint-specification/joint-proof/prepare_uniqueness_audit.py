from pathlib import Path
import hashlib,json,shutil
F=Path(__file__).resolve().parent;J=F.parent;A=F/'uniqueness-audit';X=J/'finite/checkpoint/audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not A.exists()
mods=['NativeJointOutputUniquenessCertificate','NativeJointRelationUniquenessCertificate','NativeJointUniquenessMeaning']
builds=['uniqueness-build-2','relation-uniqueness-build-1','meaning-build-1']
hashes=['86f6a873010d8a02fbc7628ed2ed72c12100b883fadc392f441151d1d870b036','d60b3bda8c5bd9f6f4990804dfa58f3a916f71840b65fdaef312f066b031afe0','fb7bd6b9958edc47d62602587b43c9d6d06236a582f554f218c070b48bd16a21']
co=[]
for m,b,h in zip(mods,builds,hashes):
    s=F/(m+'.lean');o=s.with_suffix('.olean');r=read(F/b/'result.json')
    assert sha(s)==h==r['source_sha256'] and sha(o)==r['artifact_sha256']
    assert r['exit_code']==0 and r['bound_inputs_unchanged'] and '-DwarningAsError=true' in r['command']
    assert sha(F/b/'inputs.json')==r['inputs_sha256']
    co.append({'module':m,'source_sha256':sha(s),'artifact_sha256':sha(o),'build':b,'build_result_sha256':sha(F/b/'result.json')})
cp=F/'uniqueness-source-cohort.json';assert not cp.exists();cp.write_text(json.dumps({'scope':'Three fixed pure-logical uniqueness certificate/meaning modules; no whole-joint wrapper or membership.','modules':co},indent=2)+'\n')
A.mkdir();shutil.copytree(X/'imports',A/'imports');origins={}
for p in sorted((X/'imports').rglob('*')):
    if p.is_file():origins[str(p.relative_to(X/'imports'))]={'path':str(p),'sha256':sha(p)}
extras=[J/'certificates/NativeJointCertificateBuilders',J/'elaboration/sentence-checkpoint/sources/elaboration/NativeJointSentenceStaged',J/'elaboration/sentence-checkpoint/sources/elaboration/NativeJointGenericSentence']
for stem in extras+[F/m for m in mods]:
    for ext in ['.lean','.olean']:
        p=stem.with_suffix(ext);out=A/'imports'/p.name
        if out.exists():assert sha(out)==sha(p)
        else:shutil.copy2(p,out)
        origins[p.name]={'path':str(p),'sha256':sha(p)}
for b in builds:shutil.copytree(F/b,A/'source-builds'/b)
text=(X/'Audit.lean').read_text();text=''.join('import '+m+'\n' for m in mods)+text[text.index('import Lean'):]
text=text.replace('NativeJointFiniteAudit','NativeJointUniquenessAudit').replace(str(J/'finite/audit'),str(A))
old='#[ `NativeJointFiniteRules, `NativeJointFiniteInference, `NativeJointFiniteChecks ]';assert old in text
text=text.replace(old,'#[ '+', '.join('`'+m for m in mods)+' ]').replace('generic finite-rule owners','pure-logical uniqueness owners')
(A/'Audit.lean').write_text(text)
runner=(X/'run.py').read_text().replace('exactly three fixed finite-sum modules','exactly three fixed pure-logical uniqueness modules')
(A/'run.py').write_text(runner)
prep={'scope':'Exact pure logical whole-output and relation uniqueness, arbitrary scalar operations and Index. All owned axioms measured, not presumed empty.','modules':mods,'source_origins':origins,'source_cohort_path':str(cp),'source_cohort_sha256':sha(cp),'template_audit_sha256':sha(X/'Audit.lean'),'template_runner_sha256':sha(X/'run.py'),'preparation_helper_sha256':sha(Path(__file__))}
(A/'preparation.json').write_text(json.dumps(prep,indent=2)+'\n');print(json.dumps({'audit':str(A),'cohort_sha256':sha(cp),'physical_import_files':len(origins)}))
