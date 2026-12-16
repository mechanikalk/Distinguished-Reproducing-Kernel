from pathlib import Path
import json,hashlib,re,datetime,collections
D=Path(__file__).parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
source=D/'Concise/ProjectiveFrameCalibrationDraft.lean';expected='27d20a16619f8088a3b0a85c7225576761379654bac4845237f988729eec9bad'
assert sha(source)==expected
for name in ['Concise-ProjectiveFrameCalibrationDraft','Signatures','Audit']:
 r=read(D/(name+'-result.json'));assert r['status']=='passed' and r['returncode']==0
assert (D/'Concise-ProjectiveFrameCalibrationDraft.log').read_text()==''
assert read(D/'Concise-ProjectiveFrameCalibrationDraft-result.json')['source_sha256']==expected
owned=read(D/'owned-axioms.json');routes=read(D/'routes.json');sigs=read(D/'source-signatures.json');specs=read(D/'route-config.json')
assert len({r['name'] for r in owned})==len(owned) and len(routes)==len(specs)==9 and all(r['passed'] for r in routes)
assert {r['root'] for r in routes}=={r['root'] for r in specs}
assert sigs['count']==len(sigs['rows'])==24
queries=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(D/'Signatures.log').read_text(),re.S))
by={r['name']:r for r in owned}
assert set(queries)=={r['name'] for r in sigs['rows']}
for n,a in queries.items():assert sorted(x.strip() for x in a.split(',') if x.strip())==sorted(by[n]['axioms'])
for r in owned:assert set(r['axioms'])<= {'propext','Quot.sound','Classical.choice'}
dep=read(D/'dependency-inputs.json')
for p,h in dep['files'].items():assert (D/p).is_file() and not (D/p).is_symlink() and sha(D/p)==h
assert len(dep['files'])==204
review=read(D/'independent-source-review.json');assert review['status'] == 'passed-independent-read-only-source-scope-review'
assert expected in json.dumps(review)
contract={'Concise.ProjectiveFrameCalibrationDraft':{r['name']:{'kind':r['kind'],'axioms':sorted(r['axioms'])} for r in sorted(owned,key=lambda r:r['name'])}}
(D/'owned-contract.json').write_text(json.dumps(contract,indent=2)+'\n')
(D/'main-route-config.json').write_text(json.dumps(specs,indent=2)+'\n')
files=[source,D/'Concise/ProjectiveFrameCalibrationDraft.olean',*[(D/n) for n in ['inputs.json','dependency-inputs.json','LEAN_PATH','run.py','prepare_audit.py','freeze_manifest.py','scope.md','source-signatures.json','Signatures.lean','Signatures.log','Signatures-result.json','Audit.lean','Audit.log','Audit-result.json','owned-axioms.json','routes.json','route-config.json','main-route-config.json','owned-contract.json','independent-source-review.json','Concise-ProjectiveFrameCalibrationDraft.log','Concise-ProjectiveFrameCalibrationDraft-result.json']]]
manifest={'status':'future-private-strict-owned-axiom-and-routes-passed','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':str(source.relative_to(D)),'source_sha256':expected,'canonical_integration':False,'source_promotion':False,'current_main_cohort_unchanged':106,'source_named_signatures':24,'source_named_theorems':sum(r['kind']=='theorem' for r in sigs['rows']),'owned_declarations':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned),'all_owned_builtin_memo_agree':True,'axiom_histogram':dict(collections.Counter(','.join(sorted(r['axioms'])) or '[]' for r in owned)),'required_forbidden_routes':9,'physical_inherited_artifacts':204,'parent_manifest':dep['parent_manifest'],'parent_manifest_sha256':dep['parent_manifest_sha256'],'files':{str(p.relative_to(D)):sha(p) for p in files},'scope':'Projectively calibrated auxiliary points relative to fixed O/X/unit in existing complex projective plane; derives normalization and linear identification, preserves actual incidence recipes with original recursiveValid. No supplied E or normalized vector-sum fourth point, no arbitrary uncalibrated frame identification, field reconstruction, isometry, ball closure or internal geometric certificate.'}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'status':manifest['status'],'manifest_sha256':sha(D/'manifest.json'),'owned':len(owned),'theorems':manifest['owned_theorems'],'axioms':manifest['axiom_histogram'],'routes':9},indent=2))
